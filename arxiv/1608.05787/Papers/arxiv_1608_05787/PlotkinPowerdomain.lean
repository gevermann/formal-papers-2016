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

public import PaperLib.Order.Domain.FixedPoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PFun
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Kleene Three-Valued Logic, Flat Domains, and the Plotkin Powerdomain

Formalizes the domain-theoretic foundations of Exact Real Computation (`arXiv:1608.05787v10`,
Section 1.2 & Section 2.1–2.3):

- Three-valued Kleene algebra `Kleene` (`true`, `false`, `unknown`) with strong Kleene connectives
  `kneg`, `kland`, `klor`, integer tests `intEqK`, `intLeK`, and partial real comparison `ercLt`.
- Flat domains `Flat X` (`X_⊥`) and the Plotkin powerdomain `PlotkinFlat X` (`ℙ(X_⊥)`) equipped
  with the Egli–Milner partial order, least element `{⊥}`, and `Order.IsOmegaChainComplete`.
- Single-valued embedding `PlotkinFlat.embed` (`f‡`), Kleisli extensions `PlotkinFlat.ext` (`f†`),
  binary/symmetric-pair/tuple extensions, first-argument extension `PlotkinFlat.ext1` (`f^{†₁}`),
  and primitive combinators `semcond`, `semkond`, `semchoose`, `semproj`, `semupdate`.
- `ω`-continuity of Kleisli composition and of the while-loop operator `whileOp b S`, together
  with the least fixed point `whileLfp b S` (`lfp(W(b, S))`) and its exact unrolling
  characterizations.

## Main declarations

- `Papers.arxiv_1608_05787.Kleene`, `Kleene.kneg`, `Kleene.kland`, `Kleene.klor`, `ercLt`.
- `Papers.arxiv_1608_05787.Flat`, `EgliMilnerLe`, `PlotkinFlat`,
  `PlotkinFlat.instPartialOrder`, `PlotkinFlat.instOrderBot`,
  `PlotkinFlat.instIsOmegaChainComplete`.
- `Papers.arxiv_1608_05787.PlotkinFlat.embed`, `PlotkinFlat.ext`, `PlotkinFlat.ext1`,
  `semcond`, `semkond`, `semchoose`, `semproj`, `semupdate`.
- `Papers.arxiv_1608_05787.whileOp`, `whileIter`, `whileLfp`, `whileOp_isOmegaContinuous`,
  `isLeast_fixedPoints_whileOp`, `val_mem_whileLfp_iff`, `bot_mem_whileLfp_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Kleene Three-Valued Logic and Real Comparison -/

/-- Three-valued Kleene truth values `𝕂 = {true, false, unknown}` (`Section 1.2`). -/
inductive Kleene : Type
  | tt : Kleene
  | ff : Kleene
  | uu : Kleene
  deriving DecidableEq, Repr

instance : Fintype Kleene where
  elems := {.tt, .ff, .uu}
  complete x := by cases x <;> simp

/-- Strong Kleene negation `¬̂` (`Examples 2.1(3)`). -/
def Kleene.kneg : Kleene → Kleene
  | .tt => .ff
  | .ff => .tt
  | .uu => .uu

/-- Strong Kleene conjunction `∧̂` (`Examples 2.1(3)`): `false ∧̂ unknown = false`. -/
def Kleene.kland : Kleene → Kleene → Kleene
  | .tt, b => b
  | .ff, _ => .ff
  | .uu, .ff => .ff
  | .uu, _ => .uu

/-- Strong Kleene disjunction `∨̂` (`Examples 2.1(3)`): `true ∨̂ unknown = true`. -/
def Kleene.klor : Kleene → Kleene → Kleene
  | .tt, _ => .tt
  | .ff, b => b
  | .uu, .tt => .tt
  | .uu, _ => .uu

@[simp] theorem Kleene.kneg_tt : Kleene.kneg .tt = .ff := rfl
@[simp] theorem Kleene.kneg_ff : Kleene.kneg .ff = .tt := rfl
@[simp] theorem Kleene.kneg_uu : Kleene.kneg .uu = .uu := rfl
@[simp] theorem Kleene.kneg_kneg (b : Kleene) : b.kneg.kneg = b := by cases b <;> rfl
@[simp] theorem Kleene.kland_ff_left (b : Kleene) : Kleene.kland .ff b = .ff := rfl
@[simp] theorem Kleene.kland_ff_right (b : Kleene) : Kleene.kland b .ff = .ff := by cases b <;> rfl
@[simp] theorem Kleene.kland_tt_left (b : Kleene) : Kleene.kland .tt b = b := rfl
@[simp] theorem Kleene.kland_tt_right (b : Kleene) : Kleene.kland b .tt = b := by cases b <;> rfl
@[simp] theorem Kleene.klor_tt_left (b : Kleene) : Kleene.klor .tt b = .tt := rfl
@[simp] theorem Kleene.klor_tt_right (b : Kleene) : Kleene.klor b .tt = .tt := by cases b <;> rfl
@[simp] theorem Kleene.klor_ff_left (b : Kleene) : Kleene.klor .ff b = b := rfl
@[simp] theorem Kleene.klor_ff_right (b : Kleene) : Kleene.klor b .ff = b := by cases b <;> rfl

theorem Kleene.kland_comm (a b : Kleene) : a.kland b = b.kland a := by
  cases a <;> cases b <;> rfl

theorem Kleene.klor_comm (a b : Kleene) : a.klor b = b.klor a := by
  cases a <;> cases b <;> rfl

/-- Kleenean-valued integer equality `= : ℤ × ℤ → 𝕂` (`Examples 2.1(4)`). -/
def intEqK (a b : ℤ) : Kleene := if a = b then .tt else .ff

/-- Kleenean-valued integer comparison `≤ : ℤ × ℤ → 𝕂` (`Examples 2.1(4)`). -/
def intLeK (a b : ℤ) : Kleene := if a ≤ b then .tt else .ff

/-- Kleenean-valued real comparison `⋖ : ℝ × ℝ → 𝕂` (`Equation (1.1)`, `Examples 2.1(7)`). -/
noncomputable def ercLt (x y : ℝ) : Kleene :=
  if x < y then .tt else if y < x then .ff else .uu

@[simp] theorem ercLt_eq_tt_iff (x y : ℝ) : ercLt x y = .tt ↔ x < y := by
  unfold ercLt; split_ifs <;> simp_all

@[simp] theorem ercLt_eq_ff_iff (x y : ℝ) : ercLt x y = .ff ↔ y < x := by
  unfold ercLt
  split_ifs with h1 h2
  · simp [lt_asymm h1]
  · simp [h2]
  · simp [h2]

@[simp] theorem ercLt_eq_uu_iff (x y : ℝ) : ercLt x y = .uu ↔ x = y := by
  unfold ercLt
  split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [ne_of_gt h2]
  · simp [le_antisymm (not_lt.mp h2) (not_lt.mp h1)]

/-- Precision embedding `ι(p) = 2^p : ℤ → ℝ` (`Examples 2.1(6)`). -/
noncomputable def iota (p : ℤ) : ℝ := (2 : ℝ) ^ p

theorem iota_def (p : ℤ) : iota p = (2 : ℝ) ^ p := rfl

@[simp] theorem iota_pos (p : ℤ) : 0 < iota p :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) p

theorem iota_ne_zero (p : ℤ) : iota p ≠ 0 := (iota_pos p).ne'

theorem iota_zero : iota 0 = 1 := by simp [iota]
theorem iota_one : iota 1 = 2 := by simp [iota]
theorem iota_add (a b : ℤ) : iota (a + b) = iota a * iota b := by
  simp [iota, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
theorem iota_neg (a : ℤ) : iota (-a) = (iota a)⁻¹ := by
  simp [iota, zpow_neg]
theorem iota_strictMono : StrictMono iota := fun _ _ h ↦ by
  simpa [iota] using zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h

/-! ### 2. Flat Domains `X_⊥` -/

/-- Flat domain `X_⊥` adjoining a bottom element `bot` (`⊥`) to `X` (`Section 2`). -/
inductive Flat (X : Type*) : Type _
  | bot : Flat X
  | val (x : X) : Flat X
  deriving DecidableEq, Repr

namespace Flat

/-- Flat information ordering `x ≤ y ↔ x = ⊥ ∨ x = y`. -/
def le {X : Type*} (a b : Flat X) : Prop := a = .bot ∨ a = b

instance {X : Type*} : PartialOrder (Flat X) where
  le := Flat.le
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | h
      · rfl
      · exact h.symm
    · rfl

instance {X : Type*} : OrderBot (Flat X) where
  bot := .bot
  bot_le _ := Or.inl rfl

@[simp] theorem bot_eq {X : Type*} : (⊥ : Flat X) = .bot := rfl

@[simp] theorem le_iff {X : Type*} {a b : Flat X} : a ≤ b ↔ a = .bot ∨ a = b := Iff.rfl

theorem val_le_iff {X : Type*} {x : X} {b : Flat X} :
    Flat.val x ≤ b ↔ b = Flat.val x := by
  simp [le_iff, eq_comm]

theorem val_le_val_iff {X : Type*} {x y : X} :
    Flat.val x ≤ Flat.val y ↔ x = y := by
  simp [le_iff]

/-- Converts a flat-domain function `f : X → Flat Y` to a `PFun` (`Remark 2.6(1)`). -/
def toPFun {X Y : Type*} (f : X → Flat Y) : X →. Y :=
  fun x ↦
    match f x with
    | .bot => Part.none
    | .val y => Part.some y

@[simp] theorem mem_toPFun_iff {X Y : Type*} (f : X → Flat Y) (x : X) (y : Y) :
    y ∈ toPFun f x ↔ f x = .val y := by
  unfold toPFun
  cases h : f x <;> simp [eq_comm]

/-- Converts a `PFun` to a flat-domain function (`Remark 2.6(1)`). -/
noncomputable def ofPFun {X Y : Type*} (f : X →. Y) : X → Flat Y :=
  fun x ↦ by
    classical
    exact if h : (f x).Dom then .val ((f x).get h) else .bot

@[simp] theorem ofPFun_eq_val_iff {X Y : Type*} (f : X →. Y) (x : X) (y : Y) :
    ofPFun f x = .val y ↔ y ∈ f x := by
  classical
  unfold ofPFun
  split_ifs with h
  · simp [Part.mem_eq, h, eq_comm]
  · simp [Part.mem_eq, h]

/-- Partial multiplicative inverse on `ℝ`: `0⁻¹ = ⊥` (`Examples 2.1(5)`). -/
noncomputable def realInv (x : ℝ) : Flat ℝ :=
  if x = 0 then .bot else .val x⁻¹

@[simp] theorem realInv_zero : realInv 0 = .bot := by simp [realInv]

theorem realInv_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realInv x = .val x⁻¹ := by
  simp [realInv, hx]

end Flat

/-! ### 3. Egli–Milner Ordering and Plotkin Powerdomain `ℙ(X_⊥)` -/

/-- Egli–Milner ordering on subsets of a flat domain `X_⊥` (`Section 2.3`). -/
def EgliMilnerLe {X : Type*} (p q : Set (Flat X)) : Prop :=
  (∀ x ∈ p, ∃ y ∈ q, x ≤ y) ∧ (∀ y ∈ q, ∃ x ∈ p, x ≤ y)

theorem egliMilnerLe_refl {X : Type*} (p : Set (Flat X)) : EgliMilnerLe p p :=
  ⟨fun x hx ↦ ⟨x, hx, le_rfl⟩, fun y hy ↦ ⟨y, hy, le_rfl⟩⟩

theorem egliMilnerLe_trans {X : Type*} {p q r : Set (Flat X)}
    (hpq : EgliMilnerLe p q) (hqr : EgliMilnerLe q r) : EgliMilnerLe p r :=
  ⟨fun x hx ↦
      let ⟨y, hy, hxy⟩ := hpq.1 x hx
      let ⟨z, hz, hyz⟩ := hqr.1 y hy
      ⟨z, hz, hxy.trans hyz⟩,
   fun z hz ↦
      let ⟨y, hy, hyz⟩ := hqr.2 z hz
      let ⟨x, hx, hxy⟩ := hpq.2 y hy
      ⟨x, hx, hxy.trans hyz⟩⟩

theorem egliMilnerLe_iff {X : Type*} {p q : Set (Flat X)} (hq : q.Nonempty) :
    EgliMilnerLe p q ↔
      (Flat.bot ∈ p → ∀ x, Flat.val x ∈ p → Flat.val x ∈ q) ∧
      (Flat.bot ∉ p → p = q) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun _ x hx ↦ ?_, fun hnb ↦ ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h1 (.val x) hx
      rw [Flat.val_le_iff] at hxy
      exact hxy ▸ hy
    · ext a
      constructor
      · intro ha
        cases a with
        | bot => exact absurd ha hnb
        | val x =>
          obtain ⟨y, hy, hxy⟩ := h1 (.val x) ha
          rw [Flat.val_le_iff] at hxy
          exact hxy ▸ hy
      · intro ha
        obtain ⟨x, hx, hxa⟩ := h2 a ha
        cases x with
        | bot => exact absurd hx hnb
        | val v =>
          rw [Flat.val_le_iff] at hxa
          exact hxa ▸ hx
  · intro ⟨hbot, hnobot⟩
    by_cases hp : Flat.bot ∈ p
    · refine ⟨fun x hx ↦ ?_, fun y _ ↦ ⟨.bot, hp, bot_le⟩⟩
      cases x with
      | bot => obtain ⟨y, hy⟩ := hq; exact ⟨y, hy, bot_le⟩
      | val v => exact ⟨.val v, hbot hp v hx, le_rfl⟩
    · rw [hnobot hp]
      exact egliMilnerLe_refl q

theorem egliMilnerLe_antisymm {X : Type*} {p q : Set (Flat X)}
    (hp : p.Nonempty) (hq : q.Nonempty)
    (hpq : EgliMilnerLe p q) (hqp : EgliMilnerLe q p) : p = q := by
  rw [egliMilnerLe_iff hq] at hpq
  rw [egliMilnerLe_iff hp] at hqp
  by_cases hpb : Flat.bot ∈ p
  · by_cases hqb : Flat.bot ∈ q
    · ext a
      cases a with
      | bot => exact ⟨fun _ ↦ hqb, fun _ ↦ hpb⟩
      | val v => exact ⟨hpq.1 hpb v, hqp.1 hqb v⟩
    · exact (hqp.2 hqb).symm
  · exact hpq.2 hpb

/-- The Plotkin powerdomain `ℙ(X_⊥)` over a flat domain `X_⊥`: nonempty subsets of `X ∪ {⊥}`
that are either finite or contain `⊥` (`Section 2.3`). -/
structure PlotkinFlat (X : Type*) : Type _ where
  /-- Underlying nonempty subset of `Flat X`. -/
  carrier : Set (Flat X)
  /-- Nonemptiness of the powerdomain element. -/
  nonempty : carrier.Nonempty
  /-- Plotkin finiteness condition: either finite or containing `⊥`. -/
  finite_or_bot : carrier.Finite ∨ Flat.bot ∈ carrier

namespace PlotkinFlat

instance {X : Type*} : Membership (Flat X) (PlotkinFlat X) where
  mem p x := x ∈ p.carrier

@[ext] theorem ext_set {X : Type*} {p q : PlotkinFlat X}
    (h : ∀ x : Flat X, x ∈ p ↔ x ∈ q) : p = q := by
  cases p; cases q
  congr 1
  exact Set.ext h

@[simp] theorem mem_mk {X : Type*} {s : Set (Flat X)} {hne : s.Nonempty}
    {hfin : s.Finite ∨ Flat.bot ∈ s} {x : Flat X} :
    x ∈ PlotkinFlat.mk s hne hfin ↔ x ∈ s := Iff.rfl

instance {X : Type*} : PartialOrder (PlotkinFlat X) where
  le p q := EgliMilnerLe p.carrier q.carrier
  le_refl p := egliMilnerLe_refl p.carrier
  le_trans _ _ _ := egliMilnerLe_trans
  le_antisymm p q hpq hqp := by
    cases p; cases q
    congr 1
    exact egliMilnerLe_antisymm ‹_› ‹_› hpq hqp

theorem le_iff {X : Type*} {p q : PlotkinFlat X} :
    p ≤ q ↔
      (Flat.bot ∈ p → ∀ x, Flat.val x ∈ p → Flat.val x ∈ q) ∧
      (Flat.bot ∉ p → p = q) := by
  change EgliMilnerLe p.carrier q.carrier ↔ _
  rw [egliMilnerLe_iff q.nonempty]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun hnb ↦ by cases p; cases q; congr 1; exact h2 hnb⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun hnb ↦ congrArg PlotkinFlat.carrier (h2 hnb)⟩

theorem val_mem_of_le {X : Type*} {p q : PlotkinFlat X} (hpq : p ≤ q) {x : X}
    (hx : Flat.val x ∈ p) : Flat.val x ∈ q := by
  rw [le_iff] at hpq
  by_cases hb : Flat.bot ∈ p
  · exact hpq.1 hb x hx
  · rw [← hpq.2 hb]; exact hx

theorem eq_of_le_of_bot_notMem {X : Type*} {p q : PlotkinFlat X} (hpq : p ≤ q)
    (hb : Flat.bot ∉ p) : p = q :=
  (le_iff.mp hpq).2 hb

/-- Singleton bottom element `{⊥}` in `ℙ(X_⊥)`. -/
def botElem (X : Type*) : PlotkinFlat X where
  carrier := {Flat.bot}
  nonempty := ⟨Flat.bot, rfl⟩
  finite_or_bot := Or.inr rfl

instance {X : Type*} : OrderBot (PlotkinFlat X) where
  bot := botElem X
  bot_le p := by
    rw [le_iff]
    refine ⟨fun _ x hx ↦ ?_, fun hnb ↦ absurd (show Flat.bot ∈ botElem X from rfl) hnb⟩
    cases hx

@[simp] theorem mem_bot_iff {X : Type*} {a : Flat X} : a ∈ (⊥ : PlotkinFlat X) ↔ a = .bot :=
  Iff.rfl

/-- Singleton proper element `{x}` in `ℙ(X_⊥)`. -/
def pure {X : Type*} (x : X) : PlotkinFlat X where
  carrier := {Flat.val x}
  nonempty := ⟨Flat.val x, rfl⟩
  finite_or_bot := Or.inl (Set.finite_singleton _)

@[simp] theorem mem_pure_iff {X : Type*} {x : X} {a : Flat X} :
    a ∈ pure x ↔ a = Flat.val x := Iff.rfl

/-- Embedding `f‡(x) = {f(x)}` of a flat-domain function into `ℙ(Y_⊥)` (`Section 2.3`). -/
def embed {X Y : Type*} (f : X → Flat Y) (x : X) : PlotkinFlat Y where
  carrier := {f x}
  nonempty := ⟨f x, rfl⟩
  finite_or_bot := Or.inl (Set.finite_singleton _)

@[simp] theorem mem_embed_iff {X Y : Type*} {f : X → Flat Y} {x : X} {a : Flat Y} :
    a ∈ embed f x ↔ a = f x := Iff.rfl

/-- Explicit supremum of an `ω`-chain in `ℙ(X_⊥)`. -/
noncomputable def chainSup {X : Type*} (u : ℕ → PlotkinFlat X) : PlotkinFlat X := by
  classical
  exact if h : ∃ n, Flat.bot ∉ u n then
    u h.choose
  else
    have h0 : Flat.bot ∈ (⋃ n, (u n).carrier) :=
      Set.mem_iUnion.mpr ⟨0, by push Not at h; exact h 0⟩
    ⟨⋃ n, (u n).carrier, ⟨Flat.bot, h0⟩, Or.inr h0⟩

theorem val_mem_chainSup_iff {X : Type*} {u : ℕ → PlotkinFlat X} (hu : Monotone u) (x : X) :
    Flat.val x ∈ chainSup u ↔ ∃ n, Flat.val x ∈ u n := by
  classical
  unfold chainSup
  split_ifs with h
  · constructor
    · intro hx; exact ⟨h.choose, hx⟩
    · rintro ⟨n, hn⟩
      rcases le_total n h.choose with hle | hle
      · exact val_mem_of_le (hu hle) hn
      · rw [eq_of_le_of_bot_notMem (hu hle) h.choose_spec]
        exact hn
  · exact Set.mem_iUnion

theorem bot_mem_chainSup_iff {X : Type*} {u : ℕ → PlotkinFlat X} (_hu : Monotone u) :
    Flat.bot ∈ chainSup u ↔ ∀ n, Flat.bot ∈ u n := by
  classical
  unfold chainSup
  split_ifs with h
  · constructor
    · intro hbot; exact absurd hbot h.choose_spec
    · intro hall; exact absurd (hall h.choose) h.choose_spec
  · push Not at h
    change Flat.bot ∈ (⋃ n, (u n).carrier) ↔ _
    rw [Set.mem_iUnion]
    exact ⟨fun _ ↦ h, fun _ ↦ ⟨0, h 0⟩⟩

theorem isLUB_chainSup {X : Type*} {u : ℕ → PlotkinFlat X} (hu : Monotone u) :
    IsLUB (Set.range u) (chainSup u) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    rw [le_iff]
    refine ⟨fun _ x hx ↦ (val_mem_chainSup_iff hu x).mpr ⟨n, hx⟩, fun hnb ↦ ?_⟩
    apply ext_set
    intro a
    cases a with
    | bot =>
      exact ⟨fun hb ↦ absurd hb hnb, fun hb ↦ absurd ((bot_mem_chainSup_iff hu).mp hb n) hnb⟩
    | val x =>
      rw [val_mem_chainSup_iff hu]
      refine ⟨fun hx ↦ ⟨n, hx⟩, fun ⟨m, hm⟩ ↦ ?_⟩
      rcases le_total m n with hle | hle
      · exact val_mem_of_le (hu hle) hm
      · rw [eq_of_le_of_bot_notMem (hu hle) hnb]; exact hm
  · intro w hw
    rw [le_iff]
    refine ⟨fun _ x hx ↦ ?_, fun hnb ↦ ?_⟩
    · obtain ⟨n, hn⟩ := (val_mem_chainSup_iff hu x).mp hx
      exact val_mem_of_le (hw ⟨n, rfl⟩) hn
    · have hex : ∃ n, Flat.bot ∉ u n := by
        by_contra hall
        push Not at hall
        exact hnb ((bot_mem_chainSup_iff hu).mpr hall)
      obtain ⟨n, hnb_n⟩ := hex
      have h1 : u n = chainSup u := eq_of_le_of_bot_notMem
        (by
          rw [le_iff]
          exact ⟨fun hb ↦ absurd hb hnb_n, fun _ ↦ by
            apply ext_set; intro a; cases a with
            | bot => exact ⟨fun h ↦ absurd h hnb_n, fun h ↦ absurd h hnb⟩
            | val x =>
              rw [val_mem_chainSup_iff hu]
              refine ⟨fun hx ↦ ⟨n, hx⟩, fun ⟨m, hm⟩ ↦ ?_⟩
              rcases le_total m n with hle | hle
              · exact val_mem_of_le (hu hle) hm
              · rw [eq_of_le_of_bot_notMem (hu hle) hnb_n]; exact hm⟩)
        hnb_n
      have h2 : u n = w := eq_of_le_of_bot_notMem (hw ⟨n, rfl⟩) hnb_n
      exact h1.symm.trans h2

/-- `ℙ(X_⊥)` is an `ω`-cpo (`Section 2.3`). -/
instance instIsOmegaChainComplete {X : Type*} : Order.IsOmegaChainComplete (PlotkinFlat X) where
  exists_isLUB_monotone u hu := ⟨chainSup u, isLUB_chainSup hu⟩

/-- Function spaces `X → ℙ(Y_⊥)` inherit pointwise `ω`-chain completeness. -/
instance instPiIsOmegaChainComplete {X Y : Type*} :
    Order.IsOmegaChainComplete (X → PlotkinFlat Y) where
  exists_isLUB_monotone u hu := by
    refine ⟨fun x ↦ chainSup (fun n ↦ u n x), ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ x
      exact (isLUB_chainSup (fun _ _ h ↦ hu h x)).1 ⟨n, rfl⟩
    · intro w hw x
      exact (isLUB_chainSup (fun _ _ h ↦ hu h x)).2 (Set.forall_mem_range.mpr fun n ↦ hw ⟨n, rfl⟩ x)

theorem isLUB_pi_iff {X Y : Type*} {u : ℕ → X → PlotkinFlat Y} {f : X → PlotkinFlat Y} :
    IsLUB (Set.range u) f ↔ ∀ x, IsLUB (Set.range fun n ↦ u n x) (f x) := by
  constructor
  · intro hf x
    refine ⟨Set.forall_mem_range.mpr fun n ↦ hf.1 ⟨n, rfl⟩ x, fun w hw ↦ ?_⟩
    classical
    let g : X → PlotkinFlat Y := fun y ↦ if y = x then w else f y
    have hg : g ∈ upperBounds (Set.range u) := by
      rintro _ ⟨n, rfl⟩ y
      dsimp only [g]
      split_ifs with hy
      · subst hy; exact hw ⟨n, rfl⟩
      · exact hf.1 ⟨n, rfl⟩ y
    simpa [g] using hf.2 hg x
  · intro hall
    exact ⟨Set.forall_mem_range.mpr fun n x ↦ (hall x).1 ⟨n, rfl⟩,
      fun g hg x ↦ (hall x).2 (Set.forall_mem_range.mpr fun n ↦ hg ⟨n, rfl⟩ x)⟩

theorem val_mem_omegaSup_iff {X : Type*} {u : ℕ → PlotkinFlat X} (hu : Monotone u) (x : X) :
    Flat.val x ∈ Order.omegaSup u hu ↔ ∃ n, Flat.val x ∈ u n := by
  have heq : Order.omegaSup u hu = chainSup u :=
    (Order.isLUB_omegaSup hu).unique (isLUB_chainSup hu)
  rw [heq, val_mem_chainSup_iff hu]

theorem bot_mem_omegaSup_iff {X : Type*} {u : ℕ → PlotkinFlat X} (hu : Monotone u) :
    Flat.bot ∈ Order.omegaSup u hu ↔ ∀ n, Flat.bot ∈ u n := by
  have heq : Order.omegaSup u hu = chainSup u :=
    (Order.isLUB_omegaSup hu).unique (isLUB_chainSup hu)
  rw [heq, bot_mem_chainSup_iff hu]

/-! ### 4. Kleisli Extensions (`f†`, `f^{†₁}`) and Continuity -/

/-- Underlying carrier of `PlotkinFlat.ext f p`. -/
def extCarrier {X Y : Type*} (f : X → PlotkinFlat Y) (p : PlotkinFlat X) : Set (Flat Y) :=
  {b : Flat Y |
    (b = .bot ∧ Flat.bot ∈ p) ∨ ∃ x : X, Flat.val x ∈ p ∧ b ∈ f x}

/-- Unary Kleisli extension `f† : ℙ(X_⊥) → ℙ(Y_⊥)` of `f : X → ℙ(Y_⊥)` (`Section 2.3`). -/
def ext {X Y : Type*} (f : X → PlotkinFlat Y) (p : PlotkinFlat X) : PlotkinFlat Y where
  carrier := extCarrier f p
  nonempty := by
    obtain ⟨a, ha⟩ := p.nonempty
    cases a with
    | bot => exact ⟨.bot, Or.inl ⟨rfl, ha⟩⟩
    | val x =>
      obtain ⟨b, hb⟩ := (f x).nonempty
      exact ⟨b, Or.inr ⟨x, ha, hb⟩⟩
  finite_or_bot := by
    by_cases hpb : Flat.bot ∈ p
    · exact Or.inr (Or.inl ⟨rfl, hpb⟩)
    · have hpfin : p.carrier.Finite := p.finite_or_bot.resolve_right hpb
      by_cases hfb : ∃ x, Flat.val x ∈ p ∧ Flat.bot ∈ f x
      · obtain ⟨x, hx, hbx⟩ := hfb
        exact Or.inr (Or.inr ⟨x, hx, hbx⟩)
      · push Not at hfb
        refine Or.inl ?_
        let g : Flat X → Set (Flat Y) := fun a ↦ match a with | .bot => ∅ | .val x => (f x).carrier
        have hsub : extCarrier f p ⊆ ⋃ a ∈ p.carrier, g a := by
          intro b hb
          rcases hb with ⟨_, hbot⟩ | ⟨x, hx, hbx⟩
          · exact absurd hbot hpb
          · exact Set.mem_biUnion hx hbx
        refine (hpfin.biUnion fun a ha ↦ ?_).subset hsub
        cases a with
        | bot => exact Set.finite_empty
        | val x => exact (f x).finite_or_bot.resolve_right (hfb x ha)

@[simp] theorem val_mem_ext_iff {X Y : Type*} {f : X → PlotkinFlat Y} {p : PlotkinFlat X} {y : Y} :
    Flat.val y ∈ ext f p ↔ ∃ x : X, Flat.val x ∈ p ∧ Flat.val y ∈ f x := by
  change (Flat.val y = .bot ∧ Flat.bot ∈ p) ∨ _ ↔ _
  simp

@[simp] theorem bot_mem_ext_iff {X Y : Type*} {f : X → PlotkinFlat Y} {p : PlotkinFlat X} :
    Flat.bot ∈ ext f p ↔ Flat.bot ∈ p ∨ ∃ x : X, Flat.val x ∈ p ∧ Flat.bot ∈ f x := by
  change (Flat.bot = .bot ∧ Flat.bot ∈ p) ∨ _ ↔ _
  simp

@[simp] theorem ext_pure {X Y : Type*} (f : X → PlotkinFlat Y) (x : X) :
    ext f (pure x) = f x := by
  apply ext_set; intro a; cases a <;> simp

@[simp] theorem ext_bot {X Y : Type*} (f : X → PlotkinFlat Y) :
    ext f ⊥ = ⊥ := by
  apply ext_set; intro a; cases a <;> simp

theorem ext_mono {X Y : Type*} {f₁ f₂ : X → PlotkinFlat Y} {p₁ p₂ : PlotkinFlat X}
    (hf : f₁ ≤ f₂) (hp : p₁ ≤ p₂) : ext f₁ p₁ ≤ ext f₂ p₂ := by
  rw [le_iff]
  refine ⟨fun _ y hy ↦ ?_, fun hnb ↦ ?_⟩
  · obtain ⟨x, hx, hyx⟩ := val_mem_ext_iff.mp hy
    exact val_mem_ext_iff.mpr ⟨x, val_mem_of_le hp hx, val_mem_of_le (hf x) hyx⟩
  · rw [bot_mem_ext_iff] at hnb
    push Not at hnb
    have hp_eq : p₁ = p₂ := eq_of_le_of_bot_notMem hp hnb.1
    subst hp_eq
    apply ext_set; intro a
    cases a with
    | bot =>
      rw [bot_mem_ext_iff, bot_mem_ext_iff]
      have hnb' : ¬ (Flat.bot ∈ p₁ ∨ ∃ x, Flat.val x ∈ p₁ ∧ Flat.bot ∈ f₁ x) := by
        rw [not_or]; exact ⟨hnb.1, by push Not; exact hnb.2⟩
      refine ⟨fun h ↦ absurd h hnb', fun h ↦ ?_⟩
      rcases h with hb | ⟨x, hx, hbx⟩
      · exact absurd hb hnb.1
      · rw [← eq_of_le_of_bot_notMem (hf x) (hnb.2 x hx)] at hbx
        exact absurd hbx (hnb.2 x hx)
    | val y =>
      rw [val_mem_ext_iff, val_mem_ext_iff]
      constructor
      · rintro ⟨x, hx, hyx⟩
        exact ⟨x, hx, val_mem_of_le (hf x) hyx⟩
      · rintro ⟨x, hx, hyx⟩
        rw [← eq_of_le_of_bot_notMem (hf x) (hnb.2 x hx)] at hyx
        exact ⟨x, hx, hyx⟩

theorem ext_omegaContinuous_left {X Y Z : Type*} (g : Y → PlotkinFlat Z) :
    Order.IsOmegaContinuous (fun f : X → PlotkinFlat Y ↦ fun x ↦ ext g (f x)) := by
  rw [Order.isOmegaContinuous_iff_isLUB]
  intro u f hu hf
  rw [isLUB_pi_iff] at hf ⊢
  intro x
  have hfx : f x = chainSup (fun n ↦ u n x) := (hf x).unique (isLUB_chainSup fun _ _ h ↦ hu h x)
  have hmono : Monotone fun n ↦ ext g (u n x) := fun _ _ h ↦ ext_mono le_rfl (hu h x)
  suffices h : ext g (f x) = chainSup (fun n ↦ ext g (u n x)) by
    rw [h]; exact isLUB_chainSup hmono
  apply ext_set; intro a
  cases a with
  | val z =>
    rw [val_mem_ext_iff, val_mem_chainSup_iff hmono, hfx]
    constructor
    · rintro ⟨y, hy, hzy⟩
      obtain ⟨n, hn⟩ := (val_mem_chainSup_iff (fun _ _ h ↦ hu h x) y).mp hy
      exact ⟨n, val_mem_ext_iff.mpr ⟨y, hn, hzy⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨y, hy, hzy⟩ := val_mem_ext_iff.mp hn
      exact ⟨y, (val_mem_chainSup_iff (fun _ _ h ↦ hu h x) y).mpr ⟨n, hy⟩, hzy⟩
  | bot =>
    rw [bot_mem_ext_iff, bot_mem_chainSup_iff hmono, hfx,
      bot_mem_chainSup_iff (fun _ _ h ↦ hu h x)]
    constructor
    · rintro (hall | ⟨y, hy, hby⟩) n
      · exact bot_mem_ext_iff.mpr (Or.inl (hall n))
      · obtain ⟨m, hm⟩ := (val_mem_chainSup_iff (fun _ _ h ↦ hu h x) y).mp hy
        by_cases hbn : Flat.bot ∈ u n x
        · exact bot_mem_ext_iff.mpr (Or.inl hbn)
        · rcases le_total m n with hle | hle
          · exact bot_mem_ext_iff.mpr (Or.inr ⟨y, val_mem_of_le (hu hle x) hm, hby⟩)
          · rw [eq_of_le_of_bot_notMem (hu hle x) hbn]
            exact bot_mem_ext_iff.mpr (Or.inr ⟨y, hm, hby⟩)
    · intro hall
      by_cases hbot : ∀ n, Flat.bot ∈ u n x
      · exact Or.inl hbot
      · push Not at hbot
        obtain ⟨n, hnb⟩ := hbot
        have hbn := bot_mem_ext_iff.mp (hall n)
        rcases hbn with hb | ⟨y, hy, hby⟩
        · exact absurd hb hnb
        · exact Or.inr ⟨y, (val_mem_chainSup_iff (fun _ _ h ↦ hu h x) y).mpr ⟨n, hy⟩, hby⟩

theorem ext_omegaContinuous_right {X Y Z : Type*} (f : X → PlotkinFlat Y) :
    Order.IsOmegaContinuous (fun g : Y → PlotkinFlat Z ↦ fun x ↦ ext g (f x)) := by
  rw [Order.isOmegaContinuous_iff_isLUB]
  intro u g hu hg
  rw [isLUB_pi_iff] at hg ⊢
  intro x
  have hmono : Monotone fun n ↦ ext (u n) (f x) := fun _ _ h ↦ ext_mono (hu h) le_rfl
  suffices h : ext g (f x) = chainSup (fun n ↦ ext (u n) (f x)) by
    rw [h]; exact isLUB_chainSup hmono
  have hgx : ∀ y, g y = chainSup (fun n ↦ u n y) :=
    fun y ↦ (hg y).unique (isLUB_chainSup fun _ _ h ↦ hu h y)
  apply ext_set; intro a
  cases a with
  | val z =>
    rw [val_mem_ext_iff, val_mem_chainSup_iff hmono]
    constructor
    · rintro ⟨y, hy, hzy⟩
      rw [hgx y, val_mem_chainSup_iff (fun _ _ h ↦ hu h y)] at hzy
      obtain ⟨n, hn⟩ := hzy
      exact ⟨n, val_mem_ext_iff.mpr ⟨y, hy, hn⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨y, hy, hzy⟩ := val_mem_ext_iff.mp hn
      refine ⟨y, hy, ?_⟩
      rw [hgx y, val_mem_chainSup_iff (fun _ _ h ↦ hu h y)]
      exact ⟨n, hzy⟩
  | bot =>
    rw [bot_mem_ext_iff, bot_mem_chainSup_iff hmono]
    constructor
    · rintro (hfb | ⟨y, hy, hby⟩) n
      · exact bot_mem_ext_iff.mpr (Or.inl hfb)
      · rw [hgx y, bot_mem_chainSup_iff (fun _ _ h ↦ hu h y)] at hby
        exact bot_mem_ext_iff.mpr (Or.inr ⟨y, hy, hby n⟩)
    · intro hall
      by_cases hfb : Flat.bot ∈ f x
      · exact Or.inl hfb
      · right
        have hfin : (f x).carrier.Finite := (f x).finite_or_bot.resolve_right hfb
        by_contra hnone
        push Not at hnone
        have hex : ∀ a ∈ (f x).carrier, ∃ n,
            match a with | .bot => False | .val y => Flat.bot ∉ u n y := by
          intro a ha
          cases a with
          | bot => exact absurd ha hfb
          | val y =>
            have hny := hnone y ha
            rw [hgx y, bot_mem_chainSup_iff (fun _ _ h ↦ hu h y)] at hny
            push Not at hny
            exact hny
        classical
        let pick : Flat Y → ℕ := fun a ↦ if ha : a ∈ (f x).carrier then (hex a ha).choose else 0
        let N : ℕ := hfin.toFinset.sup pick
        have hN := bot_mem_ext_iff.mp (hall N)
        rcases hN with hb | ⟨y, hy, hby⟩
        · exact hfb hb
        · have hmem : Flat.val y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hy
          have hle : (hex (.val y) hy).choose ≤ N := by
            have hsup : pick (.val y) ≤ N := Finset.le_sup (f := pick) hmem
            have hpick : pick (.val y) = (hex (.val y) hy).choose := dite_eq_left hy
            exact hpick ▸ hsup
          have hnb : Flat.bot ∉ u (hex (.val y) hy).choose y := (hex (.val y) hy).choose_spec
          have heq := eq_of_le_of_bot_notMem (hu hle y) hnb
          exact hnb (heq ▸ hby)

/-- Underlying carrier of `PlotkinFlat.extPair f p q`. -/
def extPairCarrier {X Y Z : Type*} (f : X → Y → PlotkinFlat Z)
    (p : PlotkinFlat X) (q : PlotkinFlat Y) : Set (Flat Z) :=
  {c : Flat Z |
    (c = .bot ∧ (Flat.bot ∈ p ∨ Flat.bot ∈ q)) ∨
    ∃ x y, Flat.val x ∈ p ∧ Flat.val y ∈ q ∧ c ∈ f x y}

/-- Symmetric binary Kleisli extension `f† : ℙ(X_⊥) × ℙ(Y_⊥) → ℙ(Z_⊥)` (`Section 2.3`):
`⊥ ∈ p ∨ ⊥ ∈ q` always yields `⊥`. -/
def extPair {X Y Z : Type*} (f : X → Y → PlotkinFlat Z)
    (p : PlotkinFlat X) (q : PlotkinFlat Y) : PlotkinFlat Z where
  carrier := extPairCarrier f p q
  nonempty := by
    obtain ⟨a, ha⟩ := p.nonempty
    obtain ⟨b, hb⟩ := q.nonempty
    cases a with
    | bot => exact ⟨.bot, Or.inl ⟨rfl, Or.inl ha⟩⟩
    | val x =>
      cases b with
      | bot => exact ⟨.bot, Or.inl ⟨rfl, Or.inr hb⟩⟩
      | val y =>
        obtain ⟨c, hc⟩ := (f x y).nonempty
        exact ⟨c, Or.inr ⟨x, y, ha, hb, hc⟩⟩
  finite_or_bot := by
    by_cases hpb : Flat.bot ∈ p
    · exact Or.inr (Or.inl ⟨rfl, Or.inl hpb⟩)
    · by_cases hqb : Flat.bot ∈ q
      · exact Or.inr (Or.inl ⟨rfl, Or.inr hqb⟩)
      · have hpfin := p.finite_or_bot.resolve_right hpb
        have hqfin := q.finite_or_bot.resolve_right hqb
        by_cases hfb : ∃ x y, Flat.val x ∈ p ∧ Flat.val y ∈ q ∧ Flat.bot ∈ f x y
        · obtain ⟨x, y, hx, hy, hbz⟩ := hfb
          exact Or.inr (Or.inr ⟨x, y, hx, hy, hbz⟩)
        · push Not at hfb
          refine Or.inl ?_
          let g : Flat X → Flat Y → Set (Flat Z) := fun a b ↦
            match a, b with | .val x, .val y => (f x y).carrier | _, _ => ∅
          have hsub : extPairCarrier f p q ⊆ ⋃ a ∈ p.carrier, ⋃ b ∈ q.carrier, g a b := by
            intro c hc
            rcases hc with ⟨_, h1 | h2⟩ | ⟨x, y, hx, hy, hcz⟩
            · exact absurd h1 hpb
            · exact absurd h2 hqb
            · exact Set.mem_biUnion hx (Set.mem_biUnion hy hcz)
          refine (hpfin.biUnion fun a ha ↦ hqfin.biUnion fun b hb ↦ ?_).subset hsub
          cases a with
          | bot => cases b <;> exact Set.finite_empty
          | val x =>
            cases b with
            | bot => exact Set.finite_empty
            | val y => exact (f x y).finite_or_bot.resolve_right (hfb x y ha hb)

@[simp] theorem val_mem_extPair_iff {X Y Z : Type*} {f : X → Y → PlotkinFlat Z}
    {p : PlotkinFlat X} {q : PlotkinFlat Y} {z : Z} :
    Flat.val z ∈ extPair f p q ↔
      ∃ x y, Flat.val x ∈ p ∧ Flat.val y ∈ q ∧ Flat.val z ∈ f x y := by
  change (Flat.val z = .bot ∧ _) ∨ _ ↔ _
  simp

@[simp] theorem bot_mem_extPair_iff {X Y Z : Type*} {f : X → Y → PlotkinFlat Z}
    {p : PlotkinFlat X} {q : PlotkinFlat Y} :
    Flat.bot ∈ extPair f p q ↔
      Flat.bot ∈ p ∨ Flat.bot ∈ q ∨
      ∃ x y, Flat.val x ∈ p ∧ Flat.val y ∈ q ∧ Flat.bot ∈ f x y := by
  change (Flat.bot = .bot ∧ (Flat.bot ∈ p ∨ Flat.bot ∈ q)) ∨ _ ↔ _
  simp [or_assoc]

/-- Tuple product of a finite `Fin n`-indexed family of Plotkin powerdomain elements. -/
def tupleFin {n : ℕ} {α : Fin n → Type*} (ps : ∀ i, PlotkinFlat (α i)) :
    PlotkinFlat (∀ i, α i) where
  carrier :=
    {a : Flat (∀ i, α i) |
      match a with
      | .bot => ∃ i, Flat.bot ∈ ps i
      | .val f => ∀ i, Flat.val (f i) ∈ ps i}
  nonempty := by
    by_cases hb : ∃ i, Flat.bot ∈ ps i
    · exact ⟨.bot, hb⟩
    · push Not at hb
      have hall : ∀ i, ∃ x : α i, Flat.val x ∈ ps i := fun i ↦ by
        obtain ⟨a, ha⟩ := (ps i).nonempty
        cases a with
        | bot => exact absurd ha (hb i)
        | val x => exact ⟨x, ha⟩
      classical
      exact ⟨.val (fun i ↦ (hall i).choose), fun i ↦ (hall i).choose_spec⟩
  finite_or_bot := by
    by_cases hb : ∃ i, Flat.bot ∈ ps i
    · exact Or.inr hb
    · push Not at hb
      refine Or.inl ?_
      have hfin : ∀ i, {x : α i | Flat.val x ∈ ps i}.Finite := fun i ↦ by
        have hpi := (ps i).finite_or_bot.resolve_right (hb i)
        exact hpi.preimage (fun _ _ _ _ h ↦ Flat.val.inj h)
      have hpi_fin : (Set.univ.pi fun i ↦ {x : α i | Flat.val x ∈ ps i}).Finite :=
        Set.Finite.pi fun i ↦ hfin i
      refine (hpi_fin.image Flat.val).subset ?_
      intro a ha
      cases a with
      | bot =>
        rcases ha with ⟨i, hi⟩
        exact absurd hi (hb i)
      | val f => exact ⟨f, fun i _ ↦ ha i, rfl⟩

@[simp] theorem val_mem_tupleFin_iff {n : ℕ} {α : Fin n → Type*}
    {ps : ∀ i, PlotkinFlat (α i)} {f : ∀ i, α i} :
    Flat.val f ∈ tupleFin ps ↔ ∀ i, Flat.val (f i) ∈ ps i := Iff.rfl

@[simp] theorem bot_mem_tupleFin_iff {n : ℕ} {α : Fin n → Type*}
    {ps : ∀ i, PlotkinFlat (α i)} :
    Flat.bot ∈ tupleFin ps ↔ ∃ i, Flat.bot ∈ ps i := Iff.rfl

/-- First-argument extension `f^{†₁} : ℙ(X_⊥) × Y × Z → ℙ(W_⊥)` (`Section 2.3`). -/
def ext1 {X Y Z W : Type*} (f : X → Y → Z → PlotkinFlat W)
    (p : PlotkinFlat X) (y : Y) (z : Z) : PlotkinFlat W :=
  ext (fun x ↦ f x y z) p

@[simp] theorem val_mem_ext1_iff {X Y Z W : Type*} {f : X → Y → Z → PlotkinFlat W}
    {p : PlotkinFlat X} {y : Y} {z : Z} {w : W} :
    Flat.val w ∈ ext1 f p y z ↔ ∃ x, Flat.val x ∈ p ∧ Flat.val w ∈ f x y z :=
  val_mem_ext_iff

@[simp] theorem bot_mem_ext1_iff {X Y Z W : Type*} {f : X → Y → Z → PlotkinFlat W}
    {p : PlotkinFlat X} {y : Y} {z : Z} :
    Flat.bot ∈ ext1 f p y z ↔ Flat.bot ∈ p ∨ ∃ x, Flat.val x ∈ p ∧ Flat.bot ∈ f x y z :=
  bot_mem_ext_iff

/-! ### 5. Primitive Plotkin Combinators (`Cond`, `Kond`, `choose_n`, `proj`, `update`) -/

/-- Strict conditional combinator `Cond : 𝕂 × ℙ(X_⊥) × ℙ(X_⊥) → ℙ(X_⊥)` (`Section 2.3`). -/
def semcond {X : Type*} : Kleene → PlotkinFlat X → PlotkinFlat X → PlotkinFlat X
  | .tt, p, _ => p
  | .ff, _, q => q
  | .uu, _, _ => ⊥

@[simp] theorem semcond_tt {X : Type*} (p q : PlotkinFlat X) : semcond .tt p q = p := rfl
@[simp] theorem semcond_ff {X : Type*} (p q : PlotkinFlat X) : semcond .ff p q = q := rfl
@[simp] theorem semcond_uu {X : Type*} (p q : PlotkinFlat X) : semcond .uu p q = ⊥ := rfl

/-- Continuous conditional combinator `Kond : 𝕂 × ℙ(ℝ_⊥) × ℙ(ℝ_⊥) → ℙ(ℝ_⊥)` (`Examples 2.2(6)`). -/
noncomputable def semkond (b : Kleene) (p q : PlotkinFlat ℝ) : PlotkinFlat ℝ := by
  classical
  exact match b with
    | .tt => p
    | .ff => q
    | .uu => if h : ∃ x : ℝ, p = pure x ∧ q = pure x then pure h.choose else ⊥

@[simp] theorem semkond_tt (p q : PlotkinFlat ℝ) : semkond .tt p q = p := rfl
@[simp] theorem semkond_ff (p q : PlotkinFlat ℝ) : semkond .ff p q = q := rfl

theorem semkond_uu_of_eq_pure {x : ℝ} : semkond .uu (pure x) (pure x) = pure x := by
  classical
  have h : ∃ y : ℝ, pure x = pure y ∧ pure x = pure y := ⟨x, rfl, rfl⟩
  unfold semkond
  simp only [h, ↓reduceDIte]
  have hy := h.choose_spec.1
  have hmem : Flat.val x ∈ pure h.choose := hy ▸ (by simp : Flat.val x ∈ pure x)
  rw [mem_pure_iff] at hmem
  exact congrArg pure (Flat.val.inj hmem).symm

theorem semkond_uu_eq_pure_iff {p q : PlotkinFlat ℝ} {x : ℝ} :
    semkond .uu p q = pure x ↔ p = pure x ∧ q = pure x := by
  classical
  constructor
  · intro h
    unfold semkond at h
    split_ifs at h with hex
    · have hxeq : hex.choose = x := by
        have hmem : Flat.val hex.choose ∈ pure x :=
          h ▸ (by simp : Flat.val hex.choose ∈ pure hex.choose)
        exact Flat.val.inj (mem_pure_iff.mp hmem)
      exact hxeq ▸ hex.choose_spec
    · have hbot : Flat.bot ∈ pure x := h ▸ (by simp : Flat.bot ∈ (⊥ : PlotkinFlat ℝ))
      simp at hbot
  · rintro ⟨rfl, rfl⟩
    exact semkond_uu_of_eq_pure

theorem semkond_uu_of_not_singleton {p q : PlotkinFlat ℝ}
    (h : ¬ ∃ x : ℝ, p = pure x ∧ q = pure x) : semkond .uu p q = ⊥ := by
  classical
  simp [semkond, h]

/-- Nondeterministic `n`-ary choice `choose_n : 𝕂^n → ℙ(ℤ_⊥)` (`Examples 2.2(4)`). -/
def semchoose (n : ℕ) (bs : Fin n → Kleene) : PlotkinFlat ℤ :=
  if h : ∃ i : Fin n, bs i = .tt then
    { carrier := {a : Flat ℤ | ∃ i : Fin n, bs i = .tt ∧ a = Flat.val (i.1 : ℤ)}
      nonempty := let ⟨i, hi⟩ := h; ⟨Flat.val (i.1 : ℤ), i, hi, rfl⟩
      finite_or_bot := Or.inl <|
        (Set.finite_univ.image fun i : Fin n ↦ Flat.val (i.1 : ℤ)).subset
          fun _ ⟨i, _, ha⟩ ↦ ⟨i, Set.mem_univ i, ha.symm⟩ }
  else ⊥

@[simp] theorem val_mem_semchoose_iff {n : ℕ} {bs : Fin n → Kleene} {k : ℤ} :
    Flat.val k ∈ semchoose n bs ↔ ∃ i : Fin n, bs i = .tt ∧ (i.1 : ℤ) = k := by
  unfold semchoose
  split_ifs with h
  · simp only [mem_mk, Set.mem_ofPred_eq, Flat.val.injEq]
    exact ⟨fun ⟨i, hi, hk⟩ ↦ ⟨i, hi, hk.symm⟩, fun ⟨i, hi, hk⟩ ↦ ⟨i, hi, hk.symm⟩⟩
  · simp only [mem_bot_iff, reduceCtorEq, false_iff, not_exists, not_and]
    intro i hi; exact absurd ⟨i, hi⟩ h

@[simp] theorem bot_mem_semchoose_iff {n : ℕ} {bs : Fin n → Kleene} :
    Flat.bot ∈ semchoose n bs ↔ ∀ i : Fin n, bs i ≠ .tt := by
  unfold semchoose
  split_ifs with h
  · simp only [mem_mk, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false, false_iff,
      not_forall, not_not]
    exact h
  · push Not at h
    simp [h]

/-- Partial array projection `proj : X^n × ℤ → X_⊥` (`Examples 2.1(8)`). -/
def semproj {X : Type*} {n : ℕ} (v : Fin n → X) (m : ℤ) : Flat X :=
  if hm : 0 ≤ m ∧ m < n then .val (v ⟨m.toNat, by omega⟩) else .bot

@[simp] theorem semproj_eq_val_iff {X : Type*} {n : ℕ} {v : Fin n → X} {m : ℤ} {r : X} :
    semproj v m = .val r ↔ ∃ h : 0 ≤ m ∧ m < n, v ⟨m.toNat, by omega⟩ = r := by
  unfold semproj
  split_ifs with h <;> simp [h]

@[simp] theorem semproj_eq_bot_iff {X : Type*} {n : ℕ} {v : Fin n → X} {m : ℤ} :
    semproj v m = .bot ↔ ¬ (0 ≤ m ∧ m < n) := by
  unfold semproj
  split_ifs with h <;> simp [h]

/-- Partial array update `update : X^n × ℤ × X → (X^n)_⊥` (`Examples 2.1(8)`). -/
def semupdate {X : Type*} {n : ℕ} (v : Fin n → X) (m : ℤ) (r : X) : Flat (Fin n → X) :=
  if hm : 0 ≤ m ∧ m < n then
    .val (Function.update v ⟨m.toNat, by omega⟩ r)
  else .bot

@[simp] theorem semupdate_eq_val_iff {X : Type*} {n : ℕ} {v w : Fin n → X} {m : ℤ} {r : X} :
    semupdate v m r = .val w ↔
      ∃ h : 0 ≤ m ∧ m < n, Function.update v ⟨m.toNat, by omega⟩ r = w := by
  unfold semupdate
  split_ifs with h <;> simp [h]

@[simp] theorem semupdate_eq_bot_iff {X : Type*} {n : ℕ} {v : Fin n → X} {m : ℤ} {r : X} :
    semupdate v m r = .bot ↔ ¬ (0 ≤ m ∧ m < n) := by
  unfold semupdate
  split_ifs with h <;> simp [h]

/-! ### 6. While-Loop Functional `W(b, S)` and Least Fixed Point `lfp(W(b, S))` -/

/-- The domain-theoretic while-loop operator `W(b, S)(f) = Cond^{†₁} ∘ ⟨b, f† ∘ S, id‡⟩`
(`Section 2.3`, `Section 4.2`). -/
def whileOp {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X)
    (f : X → PlotkinFlat X) (σ : X) : PlotkinFlat X :=
  ext1 semcond (b σ) (ext f (S σ)) (pure σ)

theorem val_mem_whileOp_iff {X : Type*} {b : X → PlotkinFlat Kleene} {S f : X → PlotkinFlat X}
    {σ δ : X} :
    Flat.val δ ∈ whileOp b S f σ ↔
      (Flat.val Kleene.tt ∈ b σ ∧ ∃ γ, Flat.val γ ∈ S σ ∧ Flat.val δ ∈ f γ) ∨
      (Flat.val Kleene.ff ∈ b σ ∧ δ = σ) := by
  unfold whileOp
  rw [val_mem_ext1_iff]
  constructor
  · rintro ⟨k, hk, hδ⟩
    cases k with
    | tt => exact Or.inl ⟨hk, val_mem_ext_iff.mp hδ⟩
    | ff => exact Or.inr ⟨hk, Flat.val.inj (mem_pure_iff.mp hδ)⟩
    | uu => simp at hδ
  · rintro (⟨htt, γ, hγ, hδ⟩ | ⟨hff, rfl⟩)
    · exact ⟨.tt, htt, val_mem_ext_iff.mpr ⟨γ, hγ, hδ⟩⟩
    · exact ⟨.ff, hff, mem_pure_iff.mpr rfl⟩

theorem bot_mem_whileOp_iff {X : Type*} {b : X → PlotkinFlat Kleene} {S f : X → PlotkinFlat X}
    {σ : X} :
    Flat.bot ∈ whileOp b S f σ ↔
      Flat.bot ∈ b σ ∨ Flat.val Kleene.uu ∈ b σ ∨
      (Flat.val Kleene.tt ∈ b σ ∧
        (Flat.bot ∈ S σ ∨ ∃ γ, Flat.val γ ∈ S σ ∧ Flat.bot ∈ f γ)) := by
  unfold whileOp
  rw [bot_mem_ext1_iff]
  constructor
  · rintro (hb | ⟨k, hk, hbk⟩)
    · exact Or.inl hb
    · cases k with
      | tt => exact Or.inr (Or.inr ⟨hk, bot_mem_ext_iff.mp hbk⟩)
      | ff => simp at hbk
      | uu => exact Or.inr (Or.inl hk)
  · rintro (hb | huu | ⟨htt, hS⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨.uu, huu, by simp⟩
    · exact Or.inr ⟨.tt, htt, bot_mem_ext_iff.mpr hS⟩

/-- Partial composition with `Cond^{†₁}` is `ω`-continuous in the middle branch (`Section 2.3`). -/
theorem semcond_ext1_omegaContinuous {X Y : Type*} (b : X → PlotkinFlat Kleene)
    (h : X → PlotkinFlat Y) :
    Order.IsOmegaContinuous
      (fun g : X → PlotkinFlat Y ↦ fun x ↦ ext1 semcond (b x) (g x) (h x)) := by
  rw [Order.isOmegaContinuous_iff_isLUB]
  intro u g hu hg
  rw [isLUB_pi_iff] at hg ⊢
  intro x
  have hgx : g x = chainSup (fun n ↦ u n x) :=
    (hg x).unique (isLUB_chainSup fun _ _ hle ↦ hu hle x)
  have hmono : Monotone fun n ↦ ext1 semcond (b x) (u n x) (h x) := fun m n hmn ↦ by
    rw [le_iff]
    refine ⟨fun _ y hy ↦ ?_, fun hnb ↦ ?_⟩
    · obtain ⟨k, hk, hyk⟩ := val_mem_ext1_iff.mp hy
      cases k with
      | tt => exact val_mem_ext1_iff.mpr ⟨.tt, hk, val_mem_of_le (hu hmn x) hyk⟩
      | ff => exact val_mem_ext1_iff.mpr ⟨.ff, hk, hyk⟩
      | uu => simp at hyk
    · rw [bot_mem_ext1_iff] at hnb
      push Not at hnb
      apply ext_set; intro a
      cases a with
      | bot =>
        rw [bot_mem_ext1_iff, bot_mem_ext1_iff]
        have hnb' : ¬ (Flat.bot ∈ b x ∨ ∃ k, Flat.val k ∈ b x ∧
            Flat.bot ∈ semcond k (u m x) (h x)) := by
          rw [not_or]; exact ⟨hnb.1, by push Not; exact hnb.2⟩
        refine ⟨fun hb ↦ absurd hb hnb', fun hb ↦ ?_⟩
        rcases hb with hb0 | ⟨k, hk, hbk⟩
        · exact absurd hb0 hnb.1
        · cases k with
          | tt =>
            have hnb_u : Flat.bot ∉ u m x := hnb.2 .tt hk
            rw [← eq_of_le_of_bot_notMem (hu hmn x) hnb_u] at hbk
            exact absurd hbk hnb_u
          | ff => exact absurd hbk (hnb.2 .ff hk)
          | uu =>
            exact absurd (show Flat.bot ∈ semcond .uu (u m x) (h x) by simp) (hnb.2 .uu hk)
      | val y =>
        rw [val_mem_ext1_iff, val_mem_ext1_iff]
        constructor
        · rintro ⟨k, hk, hyk⟩
          cases k with
          | tt => exact ⟨.tt, hk, val_mem_of_le (hu hmn x) hyk⟩
          | ff => exact ⟨.ff, hk, hyk⟩
          | uu => simp at hyk
        · rintro ⟨k, hk, hyk⟩
          cases k with
          | tt =>
            have hnb_u : Flat.bot ∉ u m x := hnb.2 .tt hk
            rw [← eq_of_le_of_bot_notMem (hu hmn x) hnb_u] at hyk
            exact ⟨.tt, hk, hyk⟩
          | ff => exact ⟨.ff, hk, hyk⟩
          | uu => simp at hyk
  suffices heq :
      ext1 semcond (b x) (g x) (h x) = chainSup (fun n ↦ ext1 semcond (b x) (u n x) (h x)) by
    rw [heq]; exact isLUB_chainSup hmono
  apply ext_set; intro a
  cases a with
  | val y =>
    rw [val_mem_ext1_iff, val_mem_chainSup_iff hmono, hgx]
    constructor
    · rintro ⟨k, hk, hyk⟩
      cases k with
      | tt =>
        obtain ⟨n, hn⟩ := (val_mem_chainSup_iff (fun _ _ hle ↦ hu hle x) y).mp hyk
        exact ⟨n, val_mem_ext1_iff.mpr ⟨.tt, hk, hn⟩⟩
      | ff => exact ⟨0, val_mem_ext1_iff.mpr ⟨.ff, hk, hyk⟩⟩
      | uu => simp at hyk
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk, hyk⟩ := val_mem_ext1_iff.mp hn
      cases k with
      | tt =>
        exact ⟨.tt, hk, (val_mem_chainSup_iff (fun _ _ hle ↦ hu hle x) y).mpr ⟨n, hyk⟩⟩
      | ff => exact ⟨.ff, hk, hyk⟩
      | uu => simp at hyk
  | bot =>
    rw [bot_mem_ext1_iff, bot_mem_chainSup_iff hmono, hgx]
    constructor
    · rintro (hb | ⟨k, hk, hbk⟩) n
      · exact bot_mem_ext1_iff.mpr (Or.inl hb)
      · cases k with
        | tt =>
          have hall := (bot_mem_chainSup_iff (fun _ _ hle ↦ hu hle x)).mp hbk
          exact bot_mem_ext1_iff.mpr (Or.inr ⟨.tt, hk, hall n⟩)
        | ff => exact bot_mem_ext1_iff.mpr (Or.inr ⟨.ff, hk, hbk⟩)
        | uu => exact bot_mem_ext1_iff.mpr (Or.inr ⟨.uu, hk, by simp⟩)
    · intro hall
      by_cases hb : Flat.bot ∈ b x
      · exact Or.inl hb
      · by_cases huu : Flat.val Kleene.uu ∈ b x
        · exact Or.inr ⟨.uu, huu, by simp⟩
        · by_cases hff : Flat.val Kleene.ff ∈ b x ∧ Flat.bot ∈ h x
          · exact Or.inr ⟨.ff, hff.1, hff.2⟩
          · right
            have h0 := bot_mem_ext1_iff.mp (hall 0)
            have htt : Flat.val Kleene.tt ∈ b x := by
              rcases h0 with hb' | ⟨k, hk, hbk⟩
              · exact absurd hb' hb
              · cases k with
                | tt => exact hk
                | ff => exact absurd ⟨hk, hbk⟩ hff
                | uu => exact absurd hk huu
            refine ⟨.tt, htt, (bot_mem_chainSup_iff (fun _ _ hle ↦ hu hle x)).mpr fun n ↦ ?_⟩
            rcases bot_mem_ext1_iff.mp (hall n) with hb' | ⟨k, hk, hbk⟩
            · exact absurd hb' hb
            · cases k with
              | tt => exact hbk
              | ff => exact absurd ⟨hk, hbk⟩ hff
              | uu => exact absurd hk huu

/-- The while-loop operator `W(b, S)` is `ω`-order continuous (`Section 2.3`). -/
theorem whileOp_isOmegaContinuous {X : Type*} (b : X → PlotkinFlat Kleene)
    (S : X → PlotkinFlat X) : Order.IsOmegaContinuous (whileOp b S) :=
  (semcond_ext1_omegaContinuous b pure).comp (ext_omegaContinuous_right S)

/-- Finite `n`-step unrolling `W^{(n)}_{b, S} = W(b, S)^n(⊥)` (`Proof of Proposition 4.5`). -/
def whileIter {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    ℕ → X → PlotkinFlat X
  | 0 => ⊥
  | n + 1 => whileOp b S (whileIter b S n)

theorem whileIter_eq_iterate {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X)
    (n : ℕ) : whileIter b S n = (whileOp b S)^[n] ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [whileIter, ih, Function.iterate_succ_apply']

theorem whileIter_monotone {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    Monotone (whileIter b S) := by
  have hmono := (whileOp_isOmegaContinuous b S).monotone
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact hmono ih

/-- Least fixed point `lfp(W(b, S))` of the while-loop operator (`Section 2.3`, `Section 4.2`). -/
noncomputable def whileLfp {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    X → PlotkinFlat X :=
  fun σ ↦ chainSup (fun n ↦ whileIter b S n σ)

theorem val_mem_whileLfp_iff {X : Type*} {b : X → PlotkinFlat Kleene} {S : X → PlotkinFlat X}
    {σ δ : X} :
    Flat.val δ ∈ whileLfp b S σ ↔ ∃ n : ℕ, Flat.val δ ∈ whileIter b S n σ :=
  val_mem_chainSup_iff (fun _ _ h ↦ whileIter_monotone b S h σ) δ

theorem bot_mem_whileLfp_iff {X : Type*} {b : X → PlotkinFlat Kleene} {S : X → PlotkinFlat X}
    {σ : X} :
    Flat.bot ∈ whileLfp b S σ ↔ ∀ n : ℕ, Flat.bot ∈ whileIter b S n σ :=
  bot_mem_chainSup_iff (fun _ _ h ↦ whileIter_monotone b S h σ)

theorem whileLfp_eq_whileIter_of_bot_notMem {X : Type*} {b : X → PlotkinFlat Kleene}
    {S : X → PlotkinFlat X} {σ : X} (h : Flat.bot ∉ whileLfp b S σ) :
    ∃ n : ℕ, whileLfp b S σ = whileIter b S n σ ∧ Flat.bot ∉ whileIter b S n σ := by
  rw [bot_mem_whileLfp_iff] at h
  push Not at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_, hn⟩
  have hle : whileIter b S n σ ≤ whileLfp b S σ :=
    (isLUB_chainSup (fun _ _ hle ↦ whileIter_monotone b S hle σ)).1 ⟨n, rfl⟩
  exact (eq_of_le_of_bot_notMem hle hn).symm

/-- `whileLfp b S` is indeed the least fixed point of `whileOp b S` (Kleene fixed-point theorem,
`Section 2.3` & `Proof of Proposition 4.5`). -/
theorem isLeast_fixedPoints_whileOp {X : Type*} (b : X → PlotkinFlat Kleene)
    (S : X → PlotkinFlat X) :
    IsLeast (Function.fixedPoints (whileOp b S)) (whileLfp b S) := by
  have hcont := whileOp_isOmegaContinuous b S
  have hmono := whileIter_monotone b S
  have hlub : IsLUB (Set.range (whileIter b S)) (whileLfp b S) :=
    isLUB_pi_iff.mpr fun σ ↦ isLUB_chainSup (fun _ _ h ↦ hmono h σ)
  have hfix : whileOp b S (whileLfp b S) = whileLfp b S := by
    have h1 : IsLUB (Set.range (whileOp b S ∘ whileIter b S)) (whileOp b S (whileLfp b S)) :=
      (hcont ⟨hmono, hlub⟩).2
    have h2 : IsLUB (Set.range (whileOp b S ∘ whileIter b S)) (whileLfp b S) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hlub.1 ⟨n + 1, rfl⟩
      · intro w hw
        refine hlub.2 ?_
        rintro _ ⟨n, rfl⟩
        cases n with
        | zero => exact bot_le
        | succ n => exact hw ⟨n, rfl⟩
    exact h1.unique h2
  refine ⟨hfix, fun g hg ↦ hlub.2 ?_⟩
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    calc whileIter b S (n + 1) = whileOp b S (whileIter b S n) := rfl
      _ ≤ whileOp b S g := hcont.monotone ih
      _ = g := hg

theorem embed_def {X Y : Type*} (f : X → Flat Y) (x : X) :
    embed f x = ⟨{f x}, ⟨f x, rfl⟩, Or.inl (Set.finite_singleton _)⟩ := rfl

theorem semcond_def {X : Type*} (b : Kleene) (p q : PlotkinFlat X) :
    semcond b p q = match b with | .tt => p | .ff => q | .uu => ⊥ := by
  cases b <;> rfl

theorem semkond_uu_def (p q : PlotkinFlat ℝ) :
    semkond .uu p q =
      @dite _ (∃ x : ℝ, p = pure x ∧ q = pure x) (Classical.propDecidable _)
        (fun h ↦ pure h.choose) (fun _ ↦ ⊥) := rfl

theorem semproj_def {X : Type*} {n : ℕ} (v : Fin n → X) (m : ℤ) :
    semproj v m = if hm : 0 ≤ m ∧ m < n then .val (v ⟨m.toNat, by omega⟩) else .bot := rfl

theorem semupdate_def {X : Type*} {n : ℕ} (v : Fin n → X) (m : ℤ) (r : X) :
    semupdate v m r =
      if hm : 0 ≤ m ∧ m < n then .val (Function.update v ⟨m.toNat, by omega⟩ r) else .bot := rfl

theorem whileOp_def {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X)
    (f : X → PlotkinFlat X) (σ : X) :
    whileOp b S f σ = ext1 semcond (b σ) (ext f (S σ)) (pure σ) := rfl

theorem whileIter_zero {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) :
    whileIter b S 0 = ⊥ := rfl

theorem whileIter_succ {X : Type*} (b : X → PlotkinFlat Kleene) (S : X → PlotkinFlat X) (n : ℕ) :
    whileIter b S (n + 1) = whileOp b S (whileIter b S n) := rfl

end PlotkinFlat

theorem intEqK_def (a b : ℤ) : intEqK a b = if a = b then .tt else .ff := rfl

theorem intLeK_def (a b : ℤ) : intLeK a b = if a ≤ b then .tt else .ff := rfl

theorem ercLt_def (x y : ℝ) :
    ercLt x y = if x < y then .tt else if y < x then .ff else .uu := rfl

theorem Kleene.kland_uu_tt : Kleene.kland .uu .tt = .uu := rfl
theorem Kleene.kland_uu_uu : Kleene.kland .uu .uu = .uu := rfl
theorem Kleene.klor_uu_ff : Kleene.klor .uu .ff = .uu := rfl
theorem Kleene.klor_uu_uu : Kleene.klor .uu .uu = .uu := rfl

end Papers.arxiv_1608_05787
