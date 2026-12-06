module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import Papers.arxiv_1608_05787.Language

import Mathlib.Computability.Reduce
import Mathlib.Data.List.GetD
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Representations, Finite Refinement, and Slice Functions

Formalizes Section 2.1–2.2, **Fact 2.3**, **Fact 2.4**, **Remark 2.6**, and **Proposition 5.2**
of `arXiv:1608.05787v10` (`lmcs_final.tex`), built directly on `PaperLib`'s
`Weihrauch.Representation` and `Computability.IsType2Computable` infrastructure.

## Main declarations

- `Papers.arxiv_1608_05787.intRep`, `realRep`, `kleeneRep`, `finRep`, `realArrRep`, `tyRep`,
  `inputTyRep`, `unitRep`, `tupleRep`.
- `Papers.arxiv_1608_05787.intRep_computablyEquiv_ofDenumerable`,
  `realRep_computablyEquiv_cauchyRepReal`.
- `Papers.arxiv_1608_05787.IsPartialRealizer`, `IsComputablePartial`, `IsMultiRealizer`,
  `IsComputableMulti`, `IsComputablePlotkin`.
- `Papers.arxiv_1608_05787.IsPartialRealizer.of_le`, `IsMultiRealizer.of_egliMilnerLe`,
  `IsMultiRealizer.of_subset` (**Fact 2.3**).
- `Papers.arxiv_1608_05787.HasCompactNames`,
  `exists_finite_refinement_of_isComputableMulti` (**Fact 2.4**).
- `Papers.arxiv_1608_05787.exists_slice_of_isType2Computable`,
  `exists_slice_fin_of_isType2Computable` (**Proposition 5.2**).
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 1. Integer-Stream Encoding, `Computable` Helpers, and Prefix-Consistent Search -/

/-- Canonical integer encoding compatible with `decodeInt` and `Primcodable ℤ`. -/
def encodeInt (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

/-- Canonical integer decoding `ℕ → ℤ` matching `encodeInt` (non-reducible under `simp`). -/
def decodeInt (n : ℕ) : ℤ := Denumerable.ofNat ℤ n

/-- Canonical rational encoding compatible with `Denumerable.ofNat ℚ` and `Primcodable ℚ`. -/
def encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

@[simp]
theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z :=
  Denumerable.ofNat_encode z

@[simp]
theorem encodeInt_decodeInt (n : ℕ) : encodeInt (decodeInt n) = n :=
  Denumerable.encode_ofNat n

theorem ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

theorem computable_encodeInt : Computable encodeInt := Computable.encode

theorem computable_decodeInt : Computable decodeInt := Computable.ofNat ℤ

theorem computable_encodeRat : Computable encodeRat := Computable.encode

/-- Conditional `if p a then f a else g a` preserves `Computable`. -/
theorem computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : ComputablePred p) (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ if p a then f a else g a := by
  refine (Computable.cond hp.decide hf hg).of_eq fun a ↦ ?_
  by_cases h : p a <;> simp [h]

/-- Conjunction of computable predicates. -/
theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∧ q a := by
  rcases hp with ⟨dp, hfp⟩
  rcases hq with ⟨dq, hfq⟩
  refine ⟨fun a ↦ @instDecidableAnd _ _ (dp a) (dq a),
    (Computable.cond hfp hfq (Computable.const false)).of_eq fun a ↦ ?_⟩
  by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

/-- Disjunction of computable predicates. -/
theorem computablePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a ↦ p a ∨ q a := by
  rcases hp with ⟨dp, hfp⟩
  rcases hq with ⟨dq, hfq⟩
  refine ⟨fun a ↦ @instDecidableOr _ _ (dp a) (dq a),
    (Computable.cond hfp (Computable.const true) hfq).of_eq fun a ↦ ?_⟩
  by_cases hp' : p a <;> by_cases hq' : q a <;> simp [hp', hq']

/-- Computability of `f a ≤ g a` on `ℤ` via `computablePred_rat_le`. -/
theorem computablePred_int_le {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a ≤ g a :=
  ComputablePred.computable_of_manyOneReducible
    ⟨_, (computable_rat_ofInt.comp hf).pair (computable_rat_ofInt.comp hg),
      fun _ ↦ by dsimp only; exact Int.cast_le.symm⟩ computablePred_rat_le

/-- Computability of `f a < g a` on `ℤ` via `computablePred_rat_lt`. -/
theorem computablePred_int_lt {α : Type*} [Primcodable α] {f g : α → ℤ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a < g a :=
  ComputablePred.computable_of_manyOneReducible
    ⟨_, (computable_rat_ofInt.comp hf).pair (computable_rat_ofInt.comp hg),
      fun _ ↦ by dsimp only; exact Int.cast_lt.symm⟩ computablePred_rat_lt

/-- Decode a Baire stream `ℕ → ℕ` as an integer stream `ℕ → ℤ` via `decodeInt`. -/
def intStream (p : ℕ → ℕ) (n : ℕ) : ℤ := decodeInt (p n)

/-- Encode an integer stream `ℕ → ℤ` as a Baire stream `ℕ → ℕ` via `encodeInt`. -/
def natStreamOfInt (φ : ℕ → ℤ) (n : ℕ) : ℕ := encodeInt (φ n)

@[simp]
theorem intStream_apply (p : ℕ → ℕ) (n : ℕ) : intStream p n = decodeInt (p n) := rfl

@[simp]
theorem natStreamOfInt_apply (φ : ℕ → ℤ) (n : ℕ) : natStreamOfInt φ n = encodeInt (φ n) := rfl

@[simp]
theorem intStream_natStreamOfInt (φ : ℕ → ℤ) : intStream (natStreamOfInt φ) = φ := by
  ext n; simp

@[simp]
theorem natStreamOfInt_intStream (p : ℕ → ℕ) : natStreamOfInt (intStream p) = p := by
  ext n; simp

/-- Top-down scan from `start` for `fuel` steps for the least `t` with `check t = some true`. -/
def firstTrueAux (check : ℕ → Option Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, start =>
    match check start with
    | none => none
    | some true => some start
    | some false => firstTrueAux check fuel (start + 1)

/-- Prefix-consistent bounded search for the least `t < w.length` with `check w t = some true`. -/
def firstTrue (check : List ℕ → ℕ → Option Bool) (w : List ℕ) : Option ℕ :=
  firstTrueAux (check w) w.length 0

private lemma firstTrueAux_eq_some_iff (check : ℕ → Option Bool) (fuel start t : ℕ) :
    firstTrueAux check fuel start = some t ↔
      start ≤ t ∧ t < start + fuel ∧ check t = some true ∧
      ∀ j, start ≤ j → j < t → check j = some false := by
  induction fuel generalizing start with
  | zero => simp [firstTrueAux]; omega
  | succ fuel ih =>
    unfold firstTrueAux
    cases hc : check start with
    | none =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hle _ ht hall
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [hc] at ht; cases ht
      · have := hall start le_rfl hlt; rw [hc] at this; cases this
    | some b =>
      cases b with
      | true =>
        simp only [Option.some.injEq]
        refine ⟨fun h ↦ by subst h; exact ⟨le_rfl, by omega, hc, fun _ _ _ ↦ by omega⟩, ?_⟩
        rintro ⟨hle, _, _, hall⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · have := hall start le_rfl hlt; rw [hc] at this; cases this
      | false =>
        rw [ih (start + 1)]
        constructor
        · rintro ⟨hle, hlt, ht, hall⟩
          refine ⟨by omega, by omega, ht, fun j hj1 hj2 ↦ ?_⟩
          rcases eq_or_lt_of_le hj1 with rfl | hgt
          · exact hc
          · exact hall j hgt hj2
        · rintro ⟨hle, hlt, ht, hall⟩
          have hne : start ≠ t := fun h ↦ by subst h; rw [hc] at ht; cases ht
          exact ⟨by omega, by omega, ht, fun j hj1 hj2 ↦ hall j (by omega) hj2⟩

theorem firstTrue_eq_some_iff {check : List ℕ → ℕ → Option Bool} {w : List ℕ} {t : ℕ} :
    firstTrue check w = some t ↔
      t < w.length ∧ check w t = some true ∧ ∀ j < t, check w j = some false := by
  simpa [firstTrue] using firstTrueAux_eq_some_iff (check w) w.length 0 t

theorem isPrefixConsistent_firstTrue {check : List ℕ → ℕ → Option Bool}
    (hcheck : IsPrefixConsistent check) :
    ∀ ⦃u v : List ℕ⦄, u <+: v → ∀ ⦃t : ℕ⦄,
      firstTrue check u = some t → firstTrue check v = some t := by
  have hc := isPrefixConsistent_iff.mp hcheck
  intro u v huv t ht
  rw [firstTrue_eq_some_iff] at ht ⊢
  exact ⟨lt_of_lt_of_le ht.1 huv.length_le, hc huv ht.2.1, fun j hj ↦ hc huv (ht.2.2 j hj)⟩

/-- Bottom-up equivalent of `firstTrueAux` for direct `Computable.nat_rec` computability. -/
def firstTrueUp (check : List ℕ → ℕ → Option Bool) (w : List ℕ) (n m : ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ ↦ Option ℕ) none
    (fun k prev ↦
      match check w (n - 1 - k) with
      | none => none
      | some true => some (n - 1 - k)
      | some false => prev)
    m

theorem firstTrueUp_eq_firstTrueAux (check : List ℕ → ℕ → Option Bool) (w : List ℕ)
    (n m : ℕ) (hm : m ≤ n) :
    firstTrueUp check w n m = firstTrueAux (check w) m (n - m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hidx : n - (k + 1) = n - 1 - k := by omega
    have hsucc : n - 1 - k + 1 = n - k := by omega
    change (match check w (n - 1 - k) with
      | none => none
      | some true => some (n - 1 - k)
      | some false => firstTrueUp check w n k) = firstTrueAux (check w) (k + 1) (n - (k + 1))
    rw [ih (Nat.le_of_succ_le hm), hidx]
    conv_rhs => rw [firstTrueAux]
    rw [hsucc]

theorem computable_firstTrue {check : List ℕ → ℕ → Option Bool} (hcheck : Computable₂ check) :
    Computable (firstTrue check) := by
  have hup : Computable fun w : List ℕ ↦ firstTrueUp check w w.length w.length := by
    have hidx : Computable fun q : List ℕ × (ℕ × Option ℕ) ↦ q.1.length - 1 - q.2.1 :=
      Primrec.nat_sub.to_comp.comp
        (Primrec.nat_sub.to_comp.comp (Computable.list_length.comp Computable.fst)
          (Computable.const 1))
        (Computable.fst.comp Computable.snd)
    have hch : Computable fun q : List ℕ × (ℕ × Option ℕ) ↦
        check q.1 (q.1.length - 1 - q.2.1) :=
      hcheck.comp Computable.fst hidx
    have hstep : Computable fun q : List ℕ × (ℕ × Option ℕ) ↦
        match check q.1 (q.1.length - 1 - q.2.1) with
        | none => none
        | some true => some (q.1.length - 1 - q.2.1)
        | some false => q.2.2 := by
      refine (Computable.option_casesOn hch (Computable.const none)
        (Computable.cond Computable.snd
          (Computable.option_some.comp (hidx.comp Computable.fst))
          (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂).of_eq fun q ↦ ?_
      cases check q.1 (q.1.length - 1 - q.2.1) with
      | none => rfl
      | some b => cases b <;> rfl
    exact Computable.nat_rec Computable.list_length (Computable.const none) hstep.to₂
  refine hup.of_eq fun w ↦ ?_
  rw [firstTrueUp_eq_firstTrueAux check w w.length w.length le_rfl, Nat.sub_self]
  rfl

/-! ### 2. Canonical Representations `δ_Z`, `δ_R`, `δ_K`, Arrays, and Products (`Section 2.1`) -/

/-- Paper integer representation `δ_Z`: `k ∈ intRep p ↔ ∀ n, intStream p n = k`. -/
def intRep : Representation ℤ where
  toPFun p := ⟨∀ n, intStream p n = intStream p 0, fun _ ↦ intStream p 0⟩
  surjective k := ⟨fun _ ↦ encodeInt k, fun _ ↦ rfl, by simp⟩

@[simp]
theorem mem_intRep_iff {p : ℕ → ℕ} {k : ℤ} :
    k ∈ intRep p ↔ ∀ n, intStream p n = k := by
  simp only [intRep, Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩ n; exact h n
  · intro h; exact ⟨fun n ↦ (h n).trans (h 0).symm, h 0⟩

theorem intRep_computablyEquiv_ofDenumerable :
    intRep.ComputablyEquiv (Representation.ofDenumerable ℤ) := by
  rw [Representation.computablyEquiv_iff]
  refine ⟨isComputableMap_iff.mpr ?_, isComputableMap_iff.mpr ?_⟩
  · refine ⟨PFun.id (ℕ → ℕ), IsType2Computable.id, isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
    rw [PFun.id_apply, Part.mem_some_iff] at hy; subst hy
    exact ⟨p, Part.mem_some p,
      Representation.mem_ofDenumerable_iff.mpr ((mem_intRep_iff.mp hxp 0).symm)⟩
  · refine ⟨fun p ↦ Part.some (fun _ ↦ p 0),
      isType2Computable_precomp (Computable.const 0), isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
    rw [PFun.id_apply, Part.mem_some_iff] at hy; subst hy
    rw [Representation.mem_ofDenumerable_iff] at hxp
    exact ⟨fun _ ↦ p 0, Part.mem_some _, mem_intRep_iff.mpr fun _ ↦ hxp.symm⟩

private lemma realRep_unique {p : ℕ → ℕ} {x y : ℝ}
    (hx : ∀ n : ℕ, |x - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ)))
    (hy : ∀ n : ℕ, |y - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    x = y := by
  by_contra hne
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (half_pos hpos))).exists
  have htri : |x - y| ≤ |x - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| +
      |y - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| := by
    have heq : x - y = (x - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) -
        (y - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by ring
    rw [heq]; exact abs_sub _ _
  have hle : |x - y| ≤ (2 : ℝ) ^ (-(n : ℤ)) + (2 : ℝ) ^ (-(n : ℤ)) :=
    htri.trans (add_le_add (hx n) (hy n))
  linarith

/-- Paper real representation `δ_R`: `x ∈ realRep p ↔ ∀ n, |x - φ(n)·2^{-n}| ≤ 2^{-n}`. -/
noncomputable def realRep : Representation ℝ where
  toPFun p :=
    ⟨∃ x : ℝ, ∀ n : ℕ, |x - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ)),
     fun h ↦ Classical.choose h⟩
  surjective x := by
    let φ : ℕ → ℤ := fun n ↦ ⌊x * (2 : ℝ) ^ n⌋
    have hbound : ∀ n : ℕ,
        |x - (intStream (natStreamOfInt φ) n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤
          (2 : ℝ) ^ (-(n : ℤ)) := fun n ↦ by
      rw [intStream_natStreamOfInt]
      have h1 : (φ n : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
      have h2 : x * (2 : ℝ) ^ n < (φ n : ℝ) + 1 := Int.lt_floor_add_one _
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by positivity) _
      have hmul : x * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = x := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero,
          mul_one]
      rw [abs_le]; constructor <;> nlinarith
    have hex : ∃ y : ℝ, ∀ n : ℕ,
        |y - (intStream (natStreamOfInt φ) n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤
          (2 : ℝ) ^ (-(n : ℤ)) := ⟨x, hbound⟩
    exact ⟨natStreamOfInt φ, hex, realRep_unique (Classical.choose_spec hex) hbound⟩

@[simp]
theorem mem_realRep_iff {p : ℕ → ℕ} {x : ℝ} :
    x ∈ realRep p ↔
      ∀ n : ℕ, |x - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  simp only [realRep, Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hx
    have hex : ∃ y : ℝ, ∀ n : ℕ,
        |y - (intStream p n : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ)) := ⟨x, hx⟩
    exact ⟨hex, realRep_unique (Classical.choose_spec hex) hx⟩

/-- Floor on `ℚ` is computable (via unbounded search for `⌊q⌋`). -/
theorem computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (decodeInt p.2 : ℚ) :=
    computable_rat_ofInt.comp (computable_decodeInt.comp Computable.snd)
  have h1 : ComputablePred fun p : ℚ × ℕ ↦ (decodeInt p.2 : ℚ) ≤ p.1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, hz.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  have h2 : ComputablePred fun p : ℚ × ℕ ↦ p.1 < (decodeInt p.2 : ℚ) + 1 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, Computable.fst.pair (computable_rat_add.comp hz (Computable.const 1)),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (decodeInt p.2 : ℚ) ≤ p.1 ∧ p.1 < (decodeInt p.2 : ℚ) + 1 := computablePred_and h1 h2
  have hex : ∀ q : ℚ, ∃ k : ℕ, (decodeInt k : ℚ) ≤ q ∧ q < (decodeInt k : ℚ) + 1 :=
    fun q ↦ ⟨encodeInt ⌊q⌋, by
      rw [decodeInt_encodeInt]
      exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  refine (computable_decodeInt.comp (Computable.find hpred hex)).of_eq fun q ↦ ?_
  obtain ⟨hle, hlt⟩ := Nat.find_spec (hex q)
  exact (Int.floor_eq_iff.mpr ⟨hle, hlt⟩).symm

/-- `realRep` is computably equivalent to `PaperLib`'s admissible `cauchyRepReal`. -/
theorem realRep_computablyEquiv_cauchyRepReal :
    realRep.ComputablyEquiv cauchyRepReal := by
  rw [Representation.computablyEquiv_iff]
  refine ⟨isComputableMap_iff.mpr ?_, isComputableMap_iff.mpr ?_⟩
  · let step : List ℕ → ℕ → Option ℕ := fun w m ↦
      (w[m + 1]?).map fun code ↦
        encodeRat ((decodeInt code : ℚ) * (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)))
    have hcomp : Computable₂ step := by
      have hget : Computable fun p : List ℕ × ℕ ↦ p.1[p.2 + 1]? :=
        Computable.list_getElem?.comp Computable.fst (Computable.succ.comp Computable.snd)
      have hf : Computable fun q : (List ℕ × ℕ) × ℕ ↦
          encodeRat ((decodeInt q.2 : ℚ) * (2 : ℚ) ^ (-((q.1.2 + 1 : ℕ) : ℤ))) := by
        have hq1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (decodeInt q.2 : ℚ) :=
          computable_rat_ofInt.comp (computable_decodeInt.comp Computable.snd)
        have hexp : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (-((q.1.2 + 1 : ℕ) : ℤ)) :=
          primrec_int_neg.to_comp.comp
            (primrec_int_ofNat.to_comp.comp
              (Computable.succ.comp (Computable.snd.comp Computable.fst)))
        have hpow : Computable fun q : (List ℕ × ℕ) × ℕ ↦
            (2 : ℚ) ^ (-((q.1.2 + 1 : ℕ) : ℤ)) :=
          computable_rat_zpow.comp (Computable.const (2 : ℚ)) hexp
        exact computable_encodeRat.comp (computable_rat_mul.comp hq1 hpow)
      exact (Computable.option_map hget hf.to₂).to₂
    have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
      dsimp only [step] at hb ⊢
      rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
      rw [isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (· + 1)) huv hc]; rfl
    let F : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some fun m ↦
      encodeRat ((intStream p (m + 1) : ℚ) * (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ)))
    have hF : IsType2Computable F := by
      refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
      rw [Part.mem_some_iff, funext_iff]
      refine ⟨fun h m ↦ ⟨m + 2, ?_⟩, fun hall m ↦ ?_⟩
      · simp [step, h m]
      · obtain ⟨n, hn⟩ := hall m
        rcases Option.map_eq_some_iff.mp hn with ⟨c, hc, hval⟩
        obtain ⟨_, hc'⟩ := List.getElem?_eq_some_iff.mp hc
        simp only [getElem_prefixWord] at hc'
        subst hc'; exact hval.symm
    refine ⟨F, hF, isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
    rw [PFun.id_apply, Part.mem_some_iff] at hy; subst hy
    refine ⟨_, Part.mem_some _, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
    rw [ofNat_encodeRat]
    have hxm := mem_realRep_iff.mp hxp (m + 1)
    push_cast at hxm ⊢
    simpa [Nat.cast_add, Nat.cast_one] using hxm
  · let step : List ℕ → ℕ → Option ℕ := fun w m ↦
      (w[m + 2]?).map fun code ↦
        encodeInt ⌊(Denumerable.ofNat ℚ code : ℚ) * (2 : ℚ) ^ m + (1 / 2 : ℚ)⌋
    have hcomp : Computable₂ step := by
      have hget : Computable fun p : List ℕ × ℕ ↦ p.1[p.2 + 2]? :=
        Computable.list_getElem?.comp Computable.fst
          (Computable.succ.comp (Computable.succ.comp Computable.snd))
      have hf : Computable fun q : (List ℕ × ℕ) × ℕ ↦
          encodeInt ⌊(Denumerable.ofNat ℚ q.2 : ℚ) * (2 : ℚ) ^ q.1.2 + (1 / 2 : ℚ)⌋ := by
        have hq1 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ Denumerable.ofNat ℚ q.2 :=
          (Computable.ofNat ℚ).comp Computable.snd
        have hpow : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (2 : ℚ) ^ q.1.2 :=
          computable_rat_pow.comp (Computable.const (2 : ℚ)) (Computable.snd.comp Computable.fst)
        have hval : Computable fun q : (List ℕ × ℕ) × ℕ ↦
            Denumerable.ofNat ℚ q.2 * (2 : ℚ) ^ q.1.2 + (1 / 2 : ℚ) :=
          computable_rat_add.comp (computable_rat_mul.comp hq1 hpow)
            (Computable.const (1 / 2 : ℚ))
        exact computable_encodeInt.comp (computable_rat_floor.comp hval)
      exact (Computable.option_map hget hf.to₂).to₂
    have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
      dsimp only [step] at hb ⊢
      rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
      rw [isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (· + 2)) huv hc]; rfl
    let F : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ Part.some fun m ↦
      encodeInt ⌊(Denumerable.ofNat ℚ (p (m + 2)) : ℚ) * (2 : ℚ) ^ m + (1 / 2 : ℚ)⌋
    have hF : IsType2Computable F := by
      refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
      rw [Part.mem_some_iff, funext_iff]
      refine ⟨fun h m ↦ ⟨m + 3, ?_⟩, fun hall m ↦ ?_⟩
      · simp [step, h m]
      · obtain ⟨n, hn⟩ := hall m
        rcases Option.map_eq_some_iff.mp hn with ⟨c, hc, hval⟩
        obtain ⟨_, hc'⟩ := List.getElem?_eq_some_iff.mp hc
        simp only [getElem_prefixWord] at hc'
        subst hc'; exact hval.symm
    refine ⟨F, hF, isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
    rw [PFun.id_apply, Part.mem_some_iff] at hy; cases hy
    refine ⟨_, Part.mem_some _, mem_realRep_iff.mpr fun m ↦ ?_⟩
    simp only [intStream_apply, decodeInt_encodeInt]
    set q : ℚ := Denumerable.ofNat ℚ (p (m + 2))
    set a : ℤ := ⌊q * (2 : ℚ) ^ m + (1 / 2 : ℚ)⌋
    have hxq : |x - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) :=
      abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 2)
    have hfl1Q : (a : ℚ) ≤ q * (2 : ℚ) ^ m + (1 / 2 : ℚ) := Int.floor_le _
    have hfl2Q : q * (2 : ℚ) ^ m + (1 / 2 : ℚ) < (a : ℚ) + 1 := Int.lt_floor_add_one _
    have hfl1R : (a : ℝ) ≤ (q : ℝ) * (2 : ℝ) ^ m + 1 / 2 := by
      have := Rat.cast_le (K := ℝ).mpr hfl1Q; simpa using this
    have hfl2R : (q : ℝ) * (2 : ℝ) ^ m + 1 / 2 < (a : ℝ) + 1 := by
      have := Rat.cast_lt (K := ℝ).mpr hfl2Q; simpa using this
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by positivity) _
    have hmul : (q : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℤ)) = (q : ℝ) := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero,
        mul_one]
    have hqa : |(q : ℝ) - (a : ℝ) * (2 : ℝ) ^ (-(m : ℤ))| ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [abs_le]; constructor <;> nlinarith
    have hstep2 : (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
      have : -((m + 2 : ℕ) : ℤ) = -(m : ℤ) + (-2 : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num)]; norm_num; ring
    have htri : |x - (a : ℝ) * (2 : ℝ) ^ (-(m : ℤ))| ≤
        |x - (q : ℝ)| + |(q : ℝ) - (a : ℝ) * (2 : ℝ) ^ (-(m : ℤ))| := by
      have : x - (a : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) =
          (x - (q : ℝ)) + ((q : ℝ) - (a : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

/-- Predicate stating that `p` is a valid `δ_K`-name of `b : Kleene` (`Section 2.1`). -/
def IsKleeneName (p : ℕ → ℕ) : Kleene → Prop
  | .tt => ∃ N : ℕ, (∀ i < N, intStream p i = 0) ∧ (∀ i ≥ N, intStream p i = 1)
  | .ff => ∃ N : ℕ, (∀ i < N, intStream p i = 0) ∧ (∀ i ≥ N, intStream p i = -1)
  | .uu => ∀ i : ℕ, intStream p i = 0

private lemma isKleeneName_unique {p : ℕ → ℕ} {b₁ b₂ : Kleene}
    (h₁ : IsKleeneName p b₁) (h₂ : IsKleeneName p b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂
  · rfl
  · obtain ⟨N₁, _, h1⟩ := h₁; obtain ⟨N₂, _, h2⟩ := h₂
    have e1 := h1 (max N₁ N₂) (le_max_left _ _)
    have e2 := h2 (max N₁ N₂) (le_max_right _ _)
    omega
  · obtain ⟨N₁, _, h1⟩ := h₁; have e1 := h1 N₁ le_rfl; have e2 := h₂ N₁; omega
  · obtain ⟨N₁, _, h1⟩ := h₁; obtain ⟨N₂, _, h2⟩ := h₂
    have e1 := h1 (max N₁ N₂) (le_max_left _ _)
    have e2 := h2 (max N₁ N₂) (le_max_right _ _)
    omega
  · rfl
  · obtain ⟨N₁, _, h1⟩ := h₁; have e1 := h1 N₁ le_rfl; have e2 := h₂ N₁; omega
  · obtain ⟨N₂, _, h2⟩ := h₂; have e1 := h₁ N₂; have e2 := h2 N₂ le_rfl; omega
  · obtain ⟨N₂, _, h2⟩ := h₂; have e1 := h₁ N₂; have e2 := h2 N₂ le_rfl; omega
  · rfl

/-- Paper Kleene representation `δ_K` (`Section 2.1`). -/
noncomputable def kleeneRep : Representation Kleene where
  toPFun p := ⟨∃ b : Kleene, IsKleeneName p b, fun h ↦ Classical.choose h⟩
  surjective b := by
    cases b with
    | tt =>
      have htt : IsKleeneName (fun _ ↦ encodeInt 1) .tt :=
        ⟨0, fun _ h ↦ by omega, fun _ _ ↦ by simp⟩
      have hex : ∃ c : Kleene, IsKleeneName (fun _ ↦ encodeInt 1) c := ⟨.tt, htt⟩
      exact ⟨fun _ ↦ encodeInt 1, hex, isKleeneName_unique (Classical.choose_spec hex) htt⟩
    | ff =>
      have hff : IsKleeneName (fun _ ↦ encodeInt (-1)) .ff :=
        ⟨0, fun _ h ↦ by omega, fun _ _ ↦ by simp⟩
      have hex : ∃ c : Kleene, IsKleeneName (fun _ ↦ encodeInt (-1)) c := ⟨.ff, hff⟩
      exact ⟨fun _ ↦ encodeInt (-1), hex, isKleeneName_unique (Classical.choose_spec hex) hff⟩
    | uu =>
      have huu : IsKleeneName (fun _ ↦ encodeInt 0) .uu := fun _ ↦ by simp
      have hex : ∃ c : Kleene, IsKleeneName (fun _ ↦ encodeInt 0) c := ⟨.uu, huu⟩
      exact ⟨fun _ ↦ encodeInt 0, hex, isKleeneName_unique (Classical.choose_spec hex) huu⟩

@[simp]
theorem mem_kleeneRep_iff {p : ℕ → ℕ} {b : Kleene} :
    b ∈ kleeneRep p ↔ IsKleeneName p b := by
  simp only [kleeneRep, Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro hb
    have hex : ∃ c : Kleene, IsKleeneName p c := ⟨b, hb⟩
    exact ⟨hex, isKleeneName_unique (Classical.choose_spec hex) hb⟩

/-- Canonical unit representation (all-zero stream, hence compact singleton name set). -/
def unitRep : Representation PUnit where
  toPFun p := ⟨∀ n, p n = 0, fun _ ↦ PUnit.unit⟩
  surjective _ := ⟨fun _ ↦ 0, fun _ ↦ rfl, rfl⟩

@[simp]
theorem mem_unitRep_iff {p : ℕ → ℕ} {u : PUnit} : u ∈ unitRep p ↔ ∀ n, p n = 0 := by
  cases u; simp [unitRep]

/-- Finite-product representation `δ_{X_0 × ⋯ × X_{n-1}}` via `untupleStream`, zero-padded
outside `Fin n` so name-set compactness is preserved. -/
def finRep {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) :
    Representation (∀ i : Fin n, X i) where
  toPFun p :=
    ⟨(∀ i : Fin n, (δ i (untupleStream p i.val)).Dom) ∧ (∀ k, n ≤ k → ∀ m, p (Nat.pair k m) = 0),
     fun h i ↦ (δ i (untupleStream p i.val)).get (h.1 i)⟩
  surjective x := by
    have hex : ∀ i : Fin n, ∃ q, x i ∈ δ i q := fun i ↦ (δ i).surjective (x i)
    choose q hq using hex
    let p : ℕ → ℕ := tupleStream fun k ↦ if hk : k < n then q ⟨k, hk⟩ else fun _ ↦ 0
    refine ⟨p, ⟨fun i ↦ ?_, fun k hk m ↦ ?_⟩, funext fun i ↦ ?_⟩
    · have hqi : untupleStream p i.val = q i := by
        ext m; simp [p, i.isLt]
      rw [hqi]; exact Part.dom_iff_mem.mpr ⟨x i, hq i⟩
    · have hlt : ¬ k < n := not_lt.mpr hk
      simp [p, hlt]
    · have hqi : untupleStream p i.val = q i := by
        ext m; simp [p, i.isLt]
      have hmem : x i ∈ δ i (untupleStream p i.val) := hqi ▸ hq i
      exact Part.get_eq_of_mem hmem _

@[simp]
theorem mem_finRep_iff {n : ℕ} {X : Fin n → Type*} {δ : ∀ i : Fin n, Representation (X i)}
    {p : ℕ → ℕ} {x : ∀ i : Fin n, X i} :
    x ∈ finRep δ p ↔
      (∀ i : Fin n, x i ∈ δ i (untupleStream p i.val)) ∧
      (∀ k, n ≤ k → ∀ m, p (Nat.pair k m) = 0) := by
  simp only [finRep, Part.mem_mk_iff]
  constructor
  · rintro ⟨⟨hdom, hpad⟩, rfl⟩
    exact ⟨fun i ↦ Part.get_mem (hdom i), hpad⟩
  · rintro ⟨hmem, hpad⟩
    exact ⟨⟨fun i ↦ Part.dom_iff_mem.mpr ⟨x i, hmem i⟩, hpad⟩,
      funext fun i ↦ Part.get_eq_of_mem (hmem i) _⟩

/-- Representation of fixed-length real arrays `Fin n.val → ℝ`. -/
noncomputable def realArrRep (n : ℕ+) : Representation (Fin n.val → ℝ) :=
  finRep (fun _ : Fin n.val ↦ realRep)

/-- Representation assigned to each `ERC` data type `τ : Ty`. -/
noncomputable def tyRep : (τ : Ty) → Representation τ.Val
  | .kleene => kleeneRep
  | .int => intRep
  | .real => realRep
  | .realArr n => realArrRep n

/-- Representation assigned to each input type `τ : InputTy`. -/
noncomputable def inputTyRep (τ : InputTy) : Representation τ.Val := tyRep τ.toTy

/-- Product representation assigned to a list of input types `ts : List InputTy`. -/
noncomputable def tupleRep : (ts : List InputTy) → Representation (TupleVal ts)
  | [] => unitRep
  | τ :: rest => (inputTyRep τ).prod (tupleRep rest)

/-! ### 3. Partial, Multi-Valued, and Plotkin Computability (`Section 2.1–2.3`, Fact 2.3) -/

/-- A Baire operator `F` realizes a partial function `f : X → Flat Y` (`Section 2.1`). -/
def IsPartialRealizer {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X → Flat Y) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄ ⦃y : Y⦄, x ∈ δX p → f x = .val y → ∃ q ∈ F p, y ∈ δY q

/-- Computability of a partial function `f : X → Flat Y` (`Section 2.1`). -/
def IsComputablePartial {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X → Flat Y) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsPartialRealizer δX δY f F

/-- Convert a flat-domain function `X → Flat Y` into a `PFun` `X →. Y` (`Remark 2.6(1)`). -/
def flatToPFun {X Y : Type*} (f : X → Flat Y) : X →. Y :=
  fun x ↦ match f x with | .bot => Part.none | .val y => Part.some y

/-- **Remark 2.6(1)**: partial computability into `Flat Y` is equivalent to `IsComputableMap`. -/
theorem isComputablePartial_iff_isComputableMap {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X → Flat Y} :
    IsComputablePartial δX δY f ↔ IsComputableMap δX δY (flatToPFun f) := by
  rw [isComputableMap_iff]
  refine ⟨fun ⟨F, hF, hreal⟩ ↦ ⟨F, hF, isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩,
    fun ⟨F, hF, hreal⟩ ↦ ⟨F, hF, fun p x y hxp hfx ↦ ?_⟩⟩
  · cases hfx : f x with
    | bot => simp [flatToPFun, hfx] at hy
    | val y' =>
      simp only [flatToPFun, hfx, Part.mem_some_iff] at hy; subst hy
      exact hreal hxp hfx
  · exact isRealizer_iff.mp hreal hxp (by simp [flatToPFun, hfx])

theorem isComputablePartial_of_isComputableMap_total {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X → Y}
    (hf : IsComputableMap δX δY (f : X →. Y)) :
    IsComputablePartial δX δY (fun x ↦ .val (f x)) := by
  rw [isComputablePartial_iff_isComputableMap]
  exact hf

/-- A Baire operator `F` realizes a partial multi-valued function `f : X → Set (Flat Y)`
(`Section 2.2`). -/
def IsMultiRealizer {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X → Set (Flat Y)) (F : (ℕ → ℕ) →. (ℕ → ℕ)) : Prop :=
  ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δX p → Flat.bot ∉ f x →
    ∃ q ∈ F p, ∃ y : Y, Flat.val y ∈ f x ∧ y ∈ δY q

/-- Computability of a partial multi-valued function `f : X → Set (Flat Y)` (`Section 2.2`). -/
def IsComputableMulti {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X → Set (Flat Y)) : Prop :=
  ∃ F : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable F ∧ IsMultiRealizer δX δY f F

/-- Computability of a finite partial multi-valued function `f : X → PlotkinFlat Y`
(`Section 2.3`). -/
def IsComputablePlotkin {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X → PlotkinFlat Y) : Prop :=
  IsComputableMulti δX δY (fun x ↦ (f x).carrier)

/-- **Fact 2.3 (partial functions)**: domain restriction `∀ x, g x ≤ f x` preserves realizers. -/
theorem IsPartialRealizer.of_le {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f g : X → Flat Y} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsPartialRealizer δX δY f F) (hle : ∀ x, g x ≤ f x) :
    IsPartialRealizer δX δY g F := by
  intro p x y hxp hgx
  have hle' := hle x
  rw [hgx] at hle'
  rcases hle' with h | h
  · cases h
  · exact hF hxp h.symm

theorem IsComputablePartial.of_le {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    {f g : X → Flat Y} (hf : IsComputablePartial δX δY f) (hle : ∀ x, g x ≤ f x) :
    IsComputablePartial δX δY g :=
  let ⟨F, hF, hreal⟩ := hf; ⟨F, hF, hreal.of_le hle⟩

/-- **Fact 2.3 (multi-valued, Egli-Milner)**: `∀ x, g x ⊑ f x` preserves realizers. -/
theorem IsMultiRealizer.of_egliMilnerLe {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f g : X → Set (Flat Y)} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsMultiRealizer δX δY f F) (hle : ∀ x, EgliMilnerLe (g x) (f x)) :
    IsMultiRealizer δX δY g F := by
  intro p x hxp hnb
  have hfn : Flat.bot ∉ f x := fun hbf ↦ by
    obtain ⟨a, ha, hab⟩ := (hle x).2 .bot hbf
    rcases hab with rfl | rfl <;> exact hnb ha
  obtain ⟨q, hqp, y, hyf, hyq⟩ := hF hxp hfn
  obtain ⟨a, hag, hay⟩ := (hle x).2 (.val y) hyf
  rcases hay with rfl | rfl
  · exact absurd hag hnb
  · exact ⟨q, hqp, y, hag, hyq⟩

/-- **Fact 2.3 (multi-valued, inclusion)**: `∀ x, f x ⊆ g x` preserves realizers. -/
theorem IsMultiRealizer.of_subset {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f g : X → Set (Flat Y)} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsMultiRealizer δX δY f F) (hsub : ∀ x, f x ⊆ g x) :
    IsMultiRealizer δX δY g F := by
  intro p x hxp hnb
  have hfn : Flat.bot ∉ f x := fun hbf ↦ hnb (hsub x hbf)
  obtain ⟨q, hqp, y, hyf, hyq⟩ := hF hxp hfn
  exact ⟨q, hqp, y, hsub x hyf, hyq⟩

/-- **Fact 2.3 (combined)**: `∀ x, g x ⊑ f x ∨ f x ⊆ g x` preserves realizers. -/
theorem IsMultiRealizer.of_refinement {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f g : X → Set (Flat Y)} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsMultiRealizer δX δY f F) (href : ∀ x, EgliMilnerLe (g x) (f x) ∨ f x ⊆ g x) :
    IsMultiRealizer δX δY g F := by
  intro p x hxp hnb
  rcases href x with hle | hsub
  · have hfn : Flat.bot ∉ f x := fun hbf ↦ by
      obtain ⟨a, ha, hab⟩ := hle.2 .bot hbf
      rcases hab with rfl | rfl <;> exact hnb ha
    obtain ⟨q, hqp, y, hyf, hyq⟩ := hF hxp hfn
    obtain ⟨a, hag, hay⟩ := hle.2 (.val y) hyf
    rcases hay with rfl | rfl
    · exact absurd hag hnb
    · exact ⟨q, hqp, y, hag, hyq⟩
  · have hfn : Flat.bot ∉ f x := fun hbf ↦ hnb (hsub hbf)
    obtain ⟨q, hqp, y, hyf, hyq⟩ := hF hxp hfn
    exact ⟨q, hqp, y, hsub hyf, hyq⟩

theorem IsComputableMulti.of_refinement {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f g : X → Set (Flat Y)}
    (hf : IsComputableMulti δX δY f) (href : ∀ x, EgliMilnerLe (g x) (f x) ∨ f x ⊆ g x) :
    IsComputableMulti δX δY g :=
  let ⟨F, hF, hreal⟩ := hf; ⟨F, hF, hreal.of_refinement href⟩

/-! ### 4. Compactness of Name Sets and Fact 2.4 (Finite Refinement) -/

/-- A representation has compact fibers `{p | x ∈ δ p}` in Baire space `ℕ → ℕ`. -/
def HasCompactNames {X : Type*} (δ : Representation X) : Prop :=
  ∀ x : X, IsCompact {p : ℕ → ℕ | x ∈ δ p}

theorem hasCompactNames_unitRep : HasCompactNames unitRep := by
  intro u
  have heq : {p : ℕ → ℕ | u ∈ unitRep p} = {(fun _ : ℕ ↦ 0)} := by
    ext p; simp [funext_iff]
  rw [heq]; exact isCompact_singleton

theorem hasCompactNames_intRep : HasCompactNames intRep := by
  intro k
  have heq : {p : ℕ → ℕ | k ∈ intRep p} = {(fun _ : ℕ ↦ encodeInt k)} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_intRep_iff, Set.mem_singleton_iff, funext_iff]
    refine ⟨fun h n ↦ ?_, fun h n ↦ by simp [h n]⟩
    have := congrArg encodeInt (h n)
    simpa [intStream_apply] using this
  rw [heq]; exact isCompact_singleton

theorem hasCompactNames_realRep : HasCompactNames realRep := by
  intro x
  let S : ℕ → Set ℕ := fun n ↦
    {c : ℕ | |x - (decodeInt c : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤ (2 : ℝ) ^ (-(n : ℤ))}
  have heq : {p : ℕ → ℕ | x ∈ realRep p} = Set.univ.pi S := by
    ext p; simp [S, Set.mem_pi]
  rw [heq]
  refine isCompact_univ_pi fun n ↦ ?_
  have hfin : (S n).Finite := by
    let z0 : ℤ := ⌊x * (2 : ℝ) ^ n⌋
    let B : Finset ℕ :=
      {encodeInt (z0 - 1), encodeInt z0, encodeInt (z0 + 1), encodeInt (z0 + 2)}
    refine B.finite_toSet.subset fun c hc ↦ ?_
    simp only [S, Set.mem_ofPred_eq] at hc
    set z : ℤ := decodeInt c
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    have hdist : |x * (2 : ℝ) ^ n - (z : ℝ)| ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right hc hpow.le
      rw [← abs_of_pos hpow, ← abs_mul, sub_mul, mul_assoc, hmul, mul_one,
        abs_of_pos hpow, hmul] at h1
      exact h1
    have hfl1 : (z0 : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
    have hfl2 : x * (2 : ℝ) ^ n < (z0 : ℝ) + 1 := Int.lt_floor_add_one _
    have hbounds := abs_le.mp hdist
    have hz_lo : z0 - 1 ≤ z := by
      have : ((z0 - 1 : ℤ) : ℝ) < (z : ℝ) + 1 := by push_cast; linarith
      have : z0 - 1 < z + 1 := by exact_mod_cast this
      omega
    have hz_hi : z ≤ z0 + 2 := by
      have : (z : ℝ) < ((z0 + 2 : ℤ) : ℝ) := by push_cast; linarith
      have : z < z0 + 2 := by exact_mod_cast this
      omega
    have hcase : z = z0 - 1 ∨ z = z0 ∨ z = z0 + 1 ∨ z = z0 + 2 := by omega
    have hce : c = encodeInt z := (encodeInt_decodeInt c).symm
    rw [hce]
    simp only [B, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hcase with h | h | h | h <;> simp [h]
  exact hfin.isCompact

theorem hasCompactNames_prod {X Y : Type*} {δX : Representation X} {δY : Representation Y}
    (hX : HasCompactNames δX) (hY : HasCompactNames δY) :
    HasCompactNames (δX.prod δY) := by
  rintro ⟨x, y⟩
  have hcont : Continuous (fun pq : (ℕ → ℕ) × (ℕ → ℕ) ↦ pairStream pq.1 pq.2) := by
    refine continuous_pi fun n ↦ ?_
    cases hb : n.bodd with
    | false =>
      have : (fun pq : (ℕ → ℕ) × (ℕ → ℕ) ↦ pairStream pq.1 pq.2 n) =
          fun pq ↦ pq.1 n.div2 := by ext pq; rw [pairStream_apply, hb]; rfl
      rw [this]; exact (continuous_apply n.div2).comp continuous_fst
    | true =>
      have : (fun pq : (ℕ → ℕ) × (ℕ → ℕ) ↦ pairStream pq.1 pq.2 n) =
          fun pq ↦ pq.2 n.div2 := by ext pq; rw [pairStream_apply, hb]; rfl
      rw [this]; exact (continuous_apply n.div2).comp continuous_snd
  have heq : {r : ℕ → ℕ | (x, y) ∈ (δX.prod δY) r} =
      (fun pq : (ℕ → ℕ) × (ℕ → ℕ) ↦ pairStream pq.1 pq.2) ''
        ({p | x ∈ δX p} ×ˢ {q | y ∈ δY q}) := by
    ext r
    simp only [Set.mem_ofPred_eq, Representation.mem_prod_iff, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨(fstStream r, sndStream r), ⟨?_, ?_⟩, pairStream_fstStream_sndStream r⟩
      · rwa [fstStream_eq_evenSubseq]
      · rwa [sndStream_eq_oddSubseq]
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      simp [hp, hq]
  rw [heq]
  exact ((hX x).prod (hY y)).image hcont

theorem hasCompactNames_finRep {n : ℕ} {X : Fin n → Type*}
    {δ : ∀ i : Fin n, Representation (X i)} (hδ : ∀ i : Fin n, HasCompactNames (δ i)) :
    HasCompactNames (finRep δ) := by
  intro x
  let T : ℕ → Set (ℕ → ℕ) := fun k ↦
    if hk : k < n then {q | x ⟨k, hk⟩ ∈ δ ⟨k, hk⟩ q} else {(fun _ : ℕ ↦ 0)}
  have hTcomp : IsCompact (Set.univ.pi T) := by
    refine isCompact_univ_pi fun k ↦ ?_
    dsimp only [T]
    split_ifs with hk
    · exact hδ ⟨k, hk⟩ (x ⟨k, hk⟩)
    · exact isCompact_singleton
  have hcont : Continuous (tupleStream : (ℕ → ℕ → ℕ) → ℕ → ℕ) := by
    refine continuous_pi fun idx ↦ ?_
    have heq : (fun ps : ℕ → ℕ → ℕ ↦ tupleStream ps idx) =
        fun ps ↦ ps idx.unpair.1 idx.unpair.2 := funext fun ps ↦ tupleStream_apply ps idx
    rw [heq]
    exact (continuous_apply idx.unpair.2).comp (continuous_apply idx.unpair.1)
  have heq : {p : ℕ → ℕ | x ∈ finRep δ p} = tupleStream '' (Set.univ.pi T) := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_finRep_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_const]
    constructor
    · rintro ⟨hmem, hpad⟩
      refine ⟨untupleStream p, fun k ↦ ?_, tupleStream_untupleStream p⟩
      dsimp only [T]
      split_ifs with hk
      · exact hmem ⟨k, hk⟩
      · simp only [Set.mem_singleton_iff, funext_iff]
        intro m; rw [untupleStream_apply]; exact hpad k (not_lt.mp hk) m
    · rintro ⟨ps, hps, rfl⟩
      refine ⟨fun i ↦ ?_, fun k hk m ↦ ?_⟩
      · have hi := hps i.val
        simp only [T, i.isLt, ↓reduceDIte, Set.mem_ofPred_eq] at hi
        simpa using hi
      · have hk' := hps k
        simp only [T, not_lt.mpr hk, ↓reduceDIte, Set.mem_singleton_iff] at hk'
        simpa [tupleStream_pair] using congrFun hk' m
  rw [heq]
  exact hTcomp.image hcont

theorem hasCompactNames_realArrRep (n : ℕ+) : HasCompactNames (realArrRep n) :=
  hasCompactNames_finRep fun _ ↦ hasCompactNames_realRep

theorem hasCompactNames_inputTyRep (τ : InputTy) : HasCompactNames (inputTyRep τ) := by
  cases τ with
  | int => exact hasCompactNames_intRep
  | real => exact hasCompactNames_realRep
  | realArr n => exact hasCompactNames_realArrRep n

theorem hasCompactNames_tupleRep (ts : List InputTy) : HasCompactNames (tupleRep ts) := by
  induction ts with
  | nil => exact hasCompactNames_unitRep
  | cons τ rest ih => exact hasCompactNames_prod (hasCompactNames_inputTyRep τ) ih

/-- **Fact 2.4** (`fact:prelim 2`): any computable integer multi-valued function on a represented
space with compact fibers (in particular any product of `ℤ`, `ℝ`, `ℝ^n`) admits a computable
finite refinement into `PlotkinFlat ℤ` realized by the exact same Type-2 machine. -/
theorem exists_finite_refinement_of_isComputableMulti {X : Type*} {δX : Representation X}
    (hcomp : HasCompactNames δX) {f : X → Set (Flat ℤ)}
    (hf : IsComputableMulti δX intRep f) :
    ∃ g : X → PlotkinFlat ℤ,
      IsComputablePlotkin δX intRep g ∧ ∀ x, (g x).carrier ⊆ f x := by
  classical
  obtain ⟨F, hF, hreal⟩ := hf
  have hcontF := hF.isType2Continuous.continuous_dom
  have hfin : ∀ x, Flat.bot ∉ f x →
      ({a : Flat ℤ | ∃ z : ℤ, a = .val z ∧
        ∃ p, x ∈ δX p ∧ ∃ q ∈ F p, z ∈ intRep q}).Finite := by
    intro x hnb
    let N : Set (ℕ → ℕ) := {p | x ∈ δX p}
    have hNdom : ∀ p ∈ N, (F p).Dom := fun p hp ↦ by
      obtain ⟨q, hq, _⟩ := hreal hp hnb
      exact Part.dom_iff_mem.mpr ⟨q, hq⟩
    let S : Set {p : ℕ → ℕ // (F p).Dom} := Subtype.val ⁻¹' N
    have hScomp : IsCompact S := by
      have heq : S = (fun p : N ↦ (⟨p.1, hNdom p.1 p.2⟩ : {p // (F p).Dom})) '' Set.univ := by
        ext ⟨p, hp⟩; simp [S, N]
      rw [heq]
      have : CompactSpace N := isCompact_iff_compactSpace.mp (hcomp x)
      refine isCompact_univ.image ?_
      exact continuous_subtype_val.subtype_mk _
    let evalZ : {p : ℕ → ℕ // (F p).Dom} → ℤ := fun p ↦ decodeInt ((F p.1).get p.2 0)
    have hcont_dec : Continuous decodeInt := continuous_of_discreteTopology
    have heval_cont : Continuous evalZ := hcont_dec.comp ((continuous_apply 0).comp hcontF)
    have himg_fin : (evalZ '' S).Finite := (hScomp.image heval_cont).finite_of_discrete
    refine (himg_fin.image Flat.val).subset fun a ha ↦ ?_
    rcases ha with ⟨z, rfl, p, hp, q, hqp, hzq⟩
    have hdom : (F p).Dom := Part.dom_iff_mem.mpr ⟨q, hqp⟩
    refine ⟨z, ⟨⟨p, hdom⟩, hp, ?_⟩, rfl⟩
    have hqeq : (F p).get hdom = q := Part.get_eq_of_mem hqp hdom
    have hz0 : decodeInt (q 0) = z := mem_intRep_iff.mp hzq 0
    dsimp only [evalZ]
    rw [hqeq, hz0]
  let g : X → PlotkinFlat ℤ := fun x ↦
    if hnb : Flat.bot ∉ f x then
      { carrier := {a : Flat ℤ | ∃ z : ℤ, a = .val z ∧
          ∃ p, x ∈ δX p ∧ ∃ q ∈ F p, z ∈ intRep q}
        nonempty := by
          obtain ⟨p, hp⟩ := δX.surjective x
          obtain ⟨q, hqp, z, _, hzq⟩ := hreal hp hnb
          exact ⟨.val z, z, rfl, p, hp, q, hqp, hzq⟩
        finite_or_bot := Or.inl (hfin x hnb) }
    else ⊥
  refine ⟨g, ⟨F, hF, fun p x hxp hnbg ↦ ?_⟩, fun x a ha ↦ ?_⟩
  · have hnb : Flat.bot ∉ f x := by
      intro hbf
      have hgbot : g x = ⊥ := dite_eq_right (not_not.mpr hbf)
      have hnbg' : Flat.bot ∉ (g x).carrier := hnbg
      rw [hgbot] at hnbg'
      exact hnbg' rfl
    obtain ⟨q, hqp, z, _, hzq⟩ := hreal hxp hnb
    refine ⟨q, hqp, z, ?_, hzq⟩
    have hgeq : (g x).carrier = {a : Flat ℤ | ∃ z : ℤ, a = .val z ∧
        ∃ p, x ∈ δX p ∧ ∃ q ∈ F p, z ∈ intRep q} := by simp [g, hnb]
    change Flat.val z ∈ (g x).carrier
    rw [hgeq]
    exact ⟨z, rfl, p, hxp, q, hqp, hzq⟩
  · by_cases hnb : Flat.bot ∉ f x
    · have hgeq : (g x).carrier = {a : Flat ℤ | ∃ z : ℤ, a = .val z ∧
          ∃ p, x ∈ δX p ∧ ∃ q ∈ F p, z ∈ intRep q} := by simp [g, hnb]
      rw [hgeq] at ha
      rcases ha with ⟨z, rfl, p, hxp, q, hqp, hzq⟩
      obtain ⟨q', hq'p, z', hz'f, hz'q'⟩ := hreal hxp hnb
      have hqq' : q = q' := Part.mem_unique hqp hq'p
      subst hqq'
      have hzz' : z = z' := (mem_intRep_iff.mp hzq 0).symm.trans (mem_intRep_iff.mp hz'q' 0)
      exact hzz' ▸ hz'f
    · push Not at hnb
      have hgbot : g x = ⊥ := dite_eq_right (not_not.mpr hnb)
      rw [hgbot] at ha
      have ha' : a = .bot := ha
      exact ha' ▸ hnb

/-- Helper: a pointwise computable function on single stream entries gives a Type-2 computable
operator. -/
theorem isType2Computable_mapStream {f : ℕ → ℕ} (hf : Computable f) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun n ↦ f (p n)) := by
  refine IsType2Computable.of_step (step := fun w n ↦ (w[n]?).map f)
    (Computable.option_map (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (hf.comp Computable.snd).to₂).to₂
    (isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
      rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
      have hvc : v[n]? = some c :=
        isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp id) huv hc
      simp [hvc])
    fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h n ↦ ⟨n + 1, ?_⟩, fun hall n ↦ ?_⟩
  · simp [h n]
  · obtain ⟨m, hm⟩ := hall n
    rcases Option.map_eq_some_iff.mp hm with ⟨c, hc, hval⟩
    obtain ⟨_, hc'⟩ := List.getElem?_eq_some_iff.mp hc
    simp only [getElem_prefixWord] at hc'
    subst hc'; exact hval.symm

/-- Helper: a coordinatewise binary function on paired streams `(p(2n), p(2n+1))` is Type-2
computable. -/
theorem isType2Computable_zipPairStream {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some fun n ↦ f (fstStream p n) (sndStream p n)) := by
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    (w[2 * n]?).bind fun a ↦ (w[2 * n + 1]?).map fun b ↦ f a b
  have hcomp : Computable₂ step := by
    have h1 : Computable fun p : List ℕ × ℕ ↦ p.1[2 * p.2]? :=
      Computable.list_getElem?.comp Computable.fst
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
    have h2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1[2 * q.1.2 + 1]? :=
      Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.fst)))
    have hinner : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        (q.1.1[2 * q.1.2 + 1]?).map fun b ↦ f q.2 b :=
      Computable.option_map h2 (hf.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
    exact (Computable.option_bind h1 hinner.to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n c hc ↦ by
    dsimp only [step] at hc ⊢
    rcases Option.bind_eq_some_iff.mp hc with ⟨a, ha, hrest⟩
    rcases Option.map_eq_some_iff.mp hrest with ⟨b, hb, rfl⟩
    have hva : v[2 * n]? = some a :=
      isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (2 * ·)) huv ha
    have hvb : v[2 * n + 1]? = some b :=
      isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (fun m ↦ 2 * m + 1)) huv hb
    simp [hva, hvb]
  refine IsType2Computable.of_step hcomp hcons fun p q ↦ ?_
  rw [Part.mem_some_iff, funext_iff]
  refine ⟨fun h n ↦ ⟨2 * n + 2, ?_⟩, fun hall n ↦ ?_⟩
  · have hlt1 : 2 * n < (prefixWord p (2 * n + 2)).length := by simp
    have hlt2 : 2 * n + 1 < (prefixWord p (2 * n + 2)).length := by simp
    simp only [step, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
      getElem_prefixWord, Option.bind_some, Option.map_some, Option.some.injEq]
    simpa [fstStream_apply, sndStream_apply] using (h n).symm
  · obtain ⟨m, hm⟩ := hall n
    rcases Option.bind_eq_some_iff.mp hm with ⟨a, ha, hrest⟩
    rcases Option.map_eq_some_iff.mp hrest with ⟨b, hb, hval⟩
    obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨_, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    simp only [getElem_prefixWord] at ha' hb'
    subst ha' hb'
    simpa [fstStream_apply, sndStream_apply] using hval.symm

/-! ### 6. Proposition 5.2: Type-1 Slice Functions for Type-2 Machines (`p:slice`) -/

/-- **Proposition 5.2** (univariate): every Type-2 computable operator `F : (ℕ → ℕ) →. (ℕ → ℕ)`
admits a total Type-1 computable prefix-monotone slice function `barTau : List ℤ → List ℤ` whose
outputs on prefixes `prefixWord (intStream p) m` converge to `intStream q`. -/
theorem exists_slice_of_isType2Computable {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) :
    ∃ barTau : List ℤ → List ℤ,
      Computable barTau ∧
      IsPrefixMonotone barTau ∧
      ∀ ⦃p q : ℕ → ℕ⦄, q ∈ F p →
        (∀ m n, m ≤ n →
          barTau (prefixWord (intStream p) m) <+: barTau (prefixWord (intStream p) n)) ∧
        (∀ k, ∃ m, (barTau (prefixWord (intStream p) m))[k]? = some (intStream q k)) := by
  obtain ⟨φ, hcφ, hmonoφ, rfl⟩ := isType2Computable_iff.mp hF
  let barTau : List ℤ → List ℤ := fun w ↦ (φ (w.map encodeInt)).map decodeInt
  have hcomp : Computable barTau :=
    (Computable.list_map Computable.id (computable_decodeInt.comp Computable.snd).to₂).comp
      (hcφ.comp (Computable.list_map Computable.id (computable_encodeInt.comp Computable.snd).to₂))
  have hmono : IsPrefixMonotone barTau := isPrefixMonotone_iff.mpr fun u v huv ↦
    (isPrefixMonotone_iff.mp hmonoφ (huv.map encodeInt)).map decodeInt
  refine ⟨barTau, hcomp, hmono, fun p q hq ↦ ⟨fun m n hmn ↦
      isPrefixMonotone_iff.mp hmono (prefixWord_isPrefix_iff.mpr hmn), fun k ↦ ?_⟩⟩
  obtain ⟨m, hm⟩ := hmonoφ.mem_evalWordMachine_iff_exists_getElem?.mp hq k
  refine ⟨m, ?_⟩
  have hmap : (prefixWord (intStream p) m).map encodeInt = prefixWord p m := by
    refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
  simp [barTau, hmap, hm]

/-- **Proposition 5.2** (`d + 1`-variate, over `finRep`): every Type-2 computable operator `F` on
`finRep`-encoded `(d + 1)`-tuples admits a total Type-1 computable slice function
`barTau : List (List ℤ) → List ℤ` converging monotonically on equal-length prefixes. -/
theorem exists_slice_fin_of_isType2Computable {d : ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) :
    ∃ barTau : List (List ℤ) → List ℤ,
      Computable barTau ∧
      ∀ (ps : Fin (d + 1) → ℕ → ℕ) (p q : ℕ → ℕ),
        (∀ i : Fin (d + 1), untupleStream p i.val = ps i) →
        (∀ k, d + 1 ≤ k → ∀ m, p (Nat.pair k m) = 0) →
        q ∈ F p →
        (∀ m n, m ≤ n →
          barTau (List.ofFn fun i : Fin (d + 1) ↦ prefixWord (intStream (ps i)) m) <+:
          barTau (List.ofFn fun i : Fin (d + 1) ↦ prefixWord (intStream (ps i)) n)) ∧
        (∀ k, ∃ m,
          (barTau (List.ofFn fun i : Fin (d + 1) ↦ prefixWord (intStream (ps i)) m))[k]? =
            some (intStream q k)) := by
  obtain ⟨φ, hcφ, hmonoφ, rfl⟩ := isType2Computable_iff.mp hF
  let buildWord : List (List ℤ) → List ℕ := fun ws ↦
    let len := match ws with | [] => 0 | w :: _ => w.length
    (List.range len).map fun idx ↦
      if idx.unpair.1 < d + 1 then
        match ws[idx.unpair.1]? with
        | none => 0
        | some w =>
          match w[idx.unpair.2]? with
          | none => 0
          | some z => encodeInt z
      else 0
  let barTau : List (List ℤ) → List ℤ := fun ws ↦ (φ (buildWord ws)).map decodeInt
  have hbuild_comp : Computable buildWord := by
    have hlen : Computable fun ws : List (List ℤ) ↦
        match ws with | [] => 0 | w :: _ => w.length := by
      refine (Computable.option_casesOn Primrec.list_head?.to_comp (Computable.const 0)
        (Computable.list_length.comp Computable.snd).to₂).of_eq fun ws ↦ ?_
      cases ws <;> rfl
    have hcell : Computable fun q : List (List ℤ) × ℕ ↦
        if q.2.unpair.1 < d + 1 then
          match q.1[q.2.unpair.1]? with
          | none => 0
          | some w =>
            match w[q.2.unpair.2]? with
            | none => 0
            | some z => encodeInt z
        else 0 := by
      have hlt : ComputablePred fun q : List (List ℤ) × ℕ ↦ q.2.unpair.1 < d + 1 :=
        Computable.computablePred
          (Primrec.nat_lt.decide.to_comp.comp
            (Computable.fst.comp (Computable.unpair.comp Computable.snd))
            (Computable.const (d + 1)))
      have hget1 : Computable fun q : List (List ℤ) × ℕ ↦ q.1[q.2.unpair.1]? :=
        Computable.list_getElem?.comp Computable.fst
          (Computable.fst.comp (Computable.unpair.comp Computable.snd))
      have hinner : Computable fun r : (List (List ℤ) × ℕ) × List ℤ ↦
          match r.2[r.1.2.unpair.2]? with
          | none => 0
          | some z => encodeInt z := by
        have hget2 : Computable fun r : (List (List ℤ) × ℕ) × List ℤ ↦ r.2[r.1.2.unpair.2]? :=
          Computable.list_getElem?.comp Computable.snd
            (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
        refine (Computable.option_casesOn hget2 (Computable.const 0)
          (computable_encodeInt.comp Computable.snd).to₂).of_eq fun r ↦ ?_
        cases r.2[r.1.2.unpair.2]? <;> rfl
      refine (computable_ite hlt
        (Computable.option_casesOn hget1 (Computable.const 0) hinner.to₂)
        (Computable.const 0)).of_eq fun q ↦ ?_
      split_ifs with h
      · cases q.1[q.2.unpair.1]? <;> rfl
      · rfl
    have hrec : Computable fun ws : List (List ℤ) ↦
        Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
          (fun idx prev ↦ prev ++ [
            if idx.unpair.1 < d + 1 then
              match ws[idx.unpair.1]? with
              | none => 0
              | some w => match w[idx.unpair.2]? with | none => 0 | some z => encodeInt z
            else 0])
          (match ws with | [] => 0 | w :: _ => w.length) :=
      Computable.nat_rec hlen (Computable.const [])
        (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
          (hcell.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
    refine hrec.of_eq fun ws ↦ ?_
    dsimp only [buildWord]
    generalize (match ws with | [] => 0 | w :: _ => w.length) = L
    induction L with
    | zero => simp
    | succ L ih =>
      dsimp only
      rw [ih, List.range_succ, List.map_append, List.map_singleton]
  have hcomp : Computable barTau :=
    (Computable.list_map Computable.id (computable_decodeInt.comp Computable.snd).to₂).comp
      (hcφ.comp hbuild_comp)
  refine ⟨barTau, hcomp, fun ps p q hps hpad hq ↦ ?_⟩
  have hbw : ∀ m,
      buildWord (List.ofFn fun i : Fin (d + 1) ↦ prefixWord (intStream (ps i)) m) =
        prefixWord p m := fun m ↦ by
    have hlen : (match (List.ofFn fun i : Fin (d + 1) ↦ prefixWord (intStream (ps i)) m) with
        | [] => 0 | w :: _ => w.length) = m := by
      simp [List.ofFn_succ]
    refine List.ext_getElem (by simp [buildWord]) fun idx hidx1 _ ↦ ?_
    simp only [buildWord, hlen, List.length_map, List.length_range] at hidx1
    simp only [buildWord, hlen, List.getElem_map, List.getElem_range, getElem_prefixWord]
    split_ifs with hd
    · have hlt2 : idx.unpair.2 < m := lt_of_le_of_lt (Nat.unpair_right_le idx) hidx1
      have hlt1 : idx.unpair.1 < (List.ofFn fun i : Fin (d + 1) ↦
          prefixWord (intStream (ps i)) m).length := by simpa using hd
      rw [List.getElem?_eq_getElem hlt1]
      simp only [List.getElem_ofFn]
      have hlt2' : idx.unpair.2 < (prefixWord (intStream (ps ⟨idx.unpair.1, hd⟩)) m).length := by
        simpa using hlt2
      rw [List.getElem?_eq_getElem hlt2']
      simp only [getElem_prefixWord, intStream_apply, encodeInt_decodeInt]
      have := congrFun (hps ⟨idx.unpair.1, hd⟩) idx.unpair.2
      simpa [untupleStream_apply] using this.symm
    · have := hpad idx.unpair.1 (not_lt.mp hd) idx.unpair.2
      rw [Nat.pair_unpair] at this
      exact this.symm
  refine ⟨fun m n hmn ↦ ?_, fun k ↦ ?_⟩
  · simp only [barTau, hbw]
    exact (isPrefixMonotone_iff.mp hmonoφ (prefixWord_isPrefix_iff.mpr hmn)).map decodeInt
  · obtain ⟨m, hm⟩ := hmonoφ.mem_evalWordMachine_iff_exists_getElem?.mp hq k
    refine ⟨m, ?_⟩
    simp only [barTau, hbw]
    simp [hm]

theorem realArrRep_def (n : ℕ+) : realArrRep n = finRep (fun _ : Fin n.val ↦ realRep) := rfl

theorem firstTrueUp_def (check : List ℕ → ℕ → Option Bool) (w : List ℕ) (n m : ℕ) :
    firstTrueUp check w n m =
      Nat.rec (motive := fun _ ↦ Option ℕ) none
        (fun k prev ↦
          match check w (n - 1 - k) with
          | none => none
          | some true => some (n - 1 - k)
          | some false => prev)
        m := rfl

end Papers.arxiv_1608_05787
