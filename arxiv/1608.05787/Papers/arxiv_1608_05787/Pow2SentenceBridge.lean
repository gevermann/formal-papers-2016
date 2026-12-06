module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787, https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.SyntaxCoding
public import PaperLib.ModelTheory.OMinimality.PowersOfTwo

import Mathlib.Tactic.Linarith

/-!
# Locally Nameless Bridge from `RealPow2Formula` to `Language.orderedRingUnary.Sentence`

Compiles countable named-variable formulas `RealPow2Formula` over `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)`
primitive-recursively into closed `FirstOrder.Language.orderedRingUnary.Sentence` sentences via
locally nameless de Bruijn levels (`DBPow2Term`, `DBPow2Formula`), transferring van den Dries's
(1985) decidability theorem
(`FirstOrder.OrderedRing.vanDenDries_completeTheory_real_pow2_isDecidable`) to `RealPow2Formula`
(used in **Theorem 6.2(a)**, `t:Eike`, `lmcs_final.tex` lines 2466–2536).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing

/-! ### 1. Locally Nameless De Bruijn Level Syntax (`DBPow2Term`, `DBPow2Formula`) -/

section LocallyNameless

/-- Locally nameless ring terms separating free variables (`fvar`) from de Bruijn levels
(`bvar`). -/
inductive DBPow2Term : Type
  | fvar : ℕ → DBPow2Term
  | bvar : ℕ → DBPow2Term
  | zero : DBPow2Term
  | one : DBPow2Term
  | add : DBPow2Term → DBPow2Term → DBPow2Term
  | sub : DBPow2Term → DBPow2Term → DBPow2Term
  | mul : DBPow2Term → DBPow2Term → DBPow2Term
  | neg : DBPow2Term → DBPow2Term
  deriving DecidableEq, Repr

/-- Evaluates a `DBPow2Term` under free valuation `ρ : ℕ → ℝ` and level valuation `xs : ℕ → ℝ`. -/
noncomputable def DBPow2Term.eval (ρ xs : ℕ → ℝ) : DBPow2Term → ℝ
  | .fvar w => ρ w
  | .bvar l => xs l
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval ρ xs + t₂.eval ρ xs
  | .sub t₁ t₂ => t₁.eval ρ xs - t₂.eval ρ xs
  | .mul t₁ t₂ => t₁.eval ρ xs * t₂.eval ρ xs
  | .neg t => -(t.eval ρ xs)

/-- Predicate stating that every de Bruijn level in `t` is `< k`. -/
def DBPow2Term.BoundLt (k : ℕ) : DBPow2Term → Prop
  | .fvar _ | .zero | .one => True
  | .bvar l => l < k
  | .add t₁ t₂ | .sub t₁ t₂ | .mul t₁ t₂ => t₁.BoundLt k ∧ t₂.BoundLt k
  | .neg t => t.BoundLt k

theorem DBPow2Term.eval_congr_bound {k : ℕ} {t : DBPow2Term} (hb : t.BoundLt k)
    (ρ : ℕ → ℝ) {xs₁ xs₂ : ℕ → ℝ} (hxs : ∀ l < k, xs₁ l = xs₂ l) :
    t.eval ρ xs₁ = t.eval ρ xs₂ := by
  induction t with
  | fvar _ | zero | one => rfl
  | bvar l => exact hxs l hb
  | add _ _ ih₁ ih₂ => simp [DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | sub _ _ ih₁ ih₂ => simp [DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | mul _ _ ih₁ ih₂ => simp [DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | neg _ ih => simp [DBPow2Term.eval, ih hb]

/-- Explicit bijection `DBPow2Term → ℕ`. -/
def encodeDBPow2Term : DBPow2Term → ℕ
  | .zero => 0
  | .one => 1
  | .fvar w => 6 * w + 2
  | .bvar l => 6 * l + 3
  | .add t₁ t₂ => 6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 4
  | .sub t₁ t₂ => 6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 5
  | .mul t₁ t₂ => 6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 6
  | .neg t => 6 * encodeDBPow2Term t + 7

/-- Inverse decoder `ℕ → DBPow2Term`. -/
def ofNatDBPow2Term : ℕ → DBPow2Term
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let p := n / 6
    have _hp : p < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
    match n % 6 with
    | 0 => .fvar p
    | 1 => .bvar p
    | 2 => .add (ofNatDBPow2Term p.unpair.1) (ofNatDBPow2Term p.unpair.2)
    | 3 => .sub (ofNatDBPow2Term p.unpair.1) (ofNatDBPow2Term p.unpair.2)
    | 4 => .mul (ofNatDBPow2Term p.unpair.1) (ofNatDBPow2Term p.unpair.2)
    | _ => .neg (ofNatDBPow2Term p)
termination_by n => n
decreasing_by
  all_goals
    first
      | exact _hp
      | exact (Nat.unpair_left_le _).trans_lt _hp
      | exact (Nat.unpair_right_le _).trans_lt _hp

@[simp]
theorem encodeDBPow2Term_ofNatDBPow2Term (n : ℕ) :
    encodeDBPow2Term (ofNatDBPow2Term n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [ofNatDBPow2Term, encodeDBPow2Term]
    | n + 2 =>
      have hp : n / 6 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
      have h1 : (n / 6).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 6).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hp
      have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rw [ofNatDBPow2Term]
      rcases hmod with hr | hr | hr | hr | hr | hr <;>
        simp only [hr, encodeDBPow2Term, ih _ hp, ih _ h1, ih _ h2, Nat.pair_unpair] <;> omega

@[simp]
theorem ofNatDBPow2Term_encodeDBPow2Term (t : DBPow2Term) :
    ofNatDBPow2Term (encodeDBPow2Term t) = t := by
  induction t with
  | zero | one => simp [encodeDBPow2Term, ofNatDBPow2Term]
  | fvar w =>
    change ofNatDBPow2Term ((6 * w) + 2) = .fvar w
    rw [ofNatDBPow2Term]; simp
  | bvar l =>
    change ofNatDBPow2Term ((6 * l + 1) + 2) = .bvar l
    rw [ofNatDBPow2Term]; simp [mul_add_div_self]
  | add t₁ t₂ ih₁ ih₂ =>
    change ofNatDBPow2Term
      ((6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 2) + 2) = .add t₁ t₂
    rw [ofNatDBPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ =>
    change ofNatDBPow2Term
      ((6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 3) + 2) = .sub t₁ t₂
    rw [ofNatDBPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    change ofNatDBPow2Term
      ((6 * Nat.pair (encodeDBPow2Term t₁) (encodeDBPow2Term t₂) + 4) + 2) = .mul t₁ t₂
    rw [ofNatDBPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | neg t ih =>
    change ofNatDBPow2Term ((6 * encodeDBPow2Term t + 5) + 2) = .neg t
    rw [ofNatDBPow2Term]; simp [mul_add_div_self, ih]

instance instDenumerableDBPow2Term : Denumerable DBPow2Term where
  encode := encodeDBPow2Term
  decode n := some (ofNatDBPow2Term n)
  encodek t := congrArg some (ofNatDBPow2Term_encodeDBPow2Term t)
  decode_inv n := ⟨ofNatDBPow2Term n, rfl, encodeDBPow2Term_ofNatDBPow2Term n⟩

instance instPrimcodableDBPow2Term : Primcodable DBPow2Term :=
  Primcodable.ofDenumerable DBPow2Term

theorem DBPow2Term.primrec_fvar : Primrec DBPow2Term.fvar :=
  primrec_encode_leaf 6 2 DBPow2Term.fvar fun _ ↦ rfl

theorem DBPow2Term.primrec_bvar : Primrec DBPow2Term.bvar :=
  primrec_encode_leaf 6 3 DBPow2Term.bvar fun _ ↦ rfl

theorem DBPow2Term.primrec₂_add : Primrec₂ DBPow2Term.add :=
  primrec₂_encode_pair 6 4 DBPow2Term.add fun _ _ ↦ rfl

theorem DBPow2Term.primrec₂_sub : Primrec₂ DBPow2Term.sub :=
  primrec₂_encode_pair 6 5 DBPow2Term.sub fun _ _ ↦ rfl

theorem DBPow2Term.primrec₂_mul : Primrec₂ DBPow2Term.mul :=
  primrec₂_encode_pair 6 6 DBPow2Term.mul fun _ _ ↦ rfl

theorem DBPow2Term.primrec_neg : Primrec DBPow2Term.neg :=
  primrec_encode_leaf 6 7 DBPow2Term.neg fun _ ↦ rfl

theorem DBPow2Term.primrec₂_fold {α σ : Type*} [Primcodable α] [Primcodable σ]
    {ffvar : α → ℕ → σ} (hfvar : Primrec₂ ffvar)
    {fbvar : α → ℕ → σ} (hbvar : Primrec₂ fbvar)
    {fzero : α → σ} (hzero : Primrec fzero)
    {fone : α → σ} (hone : Primrec fone)
    {fadd : α → σ × σ → σ} (hadd : Primrec₂ fadd)
    {fsub : α → σ × σ → σ} (hsub : Primrec₂ fsub)
    {fmul : α → σ × σ → σ} (hmul : Primrec₂ fmul)
    {fneg : α → σ → σ} (hneg : Primrec₂ fneg) :
    Primrec₂ (fun (a : α) (t : DBPow2Term) ↦
      DBPow2Term.rec (motive := fun _ ↦ σ) (ffvar a) (fbvar a) (fzero a) (fone a)
        (fun _ _ r₁ r₂ ↦ fadd a (r₁, r₂))
        (fun _ _ r₁ r₂ ↦ fsub a (r₁, r₂))
        (fun _ _ r₁ r₂ ↦ fmul a (r₁, r₂))
        (fun _ r ↦ fneg a r) t) := by
  let F (a : α) (t : DBPow2Term) : σ :=
    DBPow2Term.rec (motive := fun _ ↦ σ) (ffvar a) (fbvar a) (fzero a) (fone a)
      (fun _ _ r₁ r₂ ↦ fadd a (r₁, r₂))
      (fun _ _ r₁ r₂ ↦ fsub a (r₁, r₂))
      (fun _ _ r₁ r₂ ↦ fmul a (r₁, r₂))
      (fun _ r ↦ fneg a r) t
  let G (a : α) (L : List σ) : Option σ :=
    let n := L.length
    if n = 0 then some (fzero a)
    else if n = 1 then some (fone a)
    else
      let m := n - 2
      let p := m / 6
      let r := m % 6
      if r = 0 then stepLeaf ffvar (a, L) p
      else if r = 1 then stepLeaf fbvar (a, L) p
      else if r = 2 then stepBinary fadd (a, L) p
      else if r = 3 then stepBinary fsub (a, L) p
      else if r = 4 then stepBinary fmul (a, L) p
      else stepUnary fneg (a, L) p
  have hn : Primrec fun x : α × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hm : Primrec fun x : α × List σ ↦ x.2.length - 2 := Primrec.nat_sub.comp hn (Primrec.const 2)
  have hp : Primrec fun x : α × List σ ↦ (x.2.length - 2) / 6 :=
    Primrec.nat_div.comp hm (Primrec.const 6)
  have hr : Primrec fun x : α × List σ ↦ (x.2.length - 2) % 6 :=
    Primrec.nat_mod.comp hm (Primrec.const 6)
  have hzOpt : Primrec fun x : α × List σ ↦ some (fzero x.1) :=
    Primrec.option_some.comp (hzero.comp Primrec.fst)
  have hoOpt : Primrec fun x : α × List σ ↦ some (fone x.1) :=
    Primrec.option_some.comp (hone.comp Primrec.fst)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) hzOpt
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) hoOpt
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_stepLeaf hfvar hp)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stepLeaf hbvar hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stepBinary hadd hp)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_stepBinary hsub hp)
                (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) (primrec_stepBinary hmul hp)
                  (primrec_stepUnary hneg hp)))))))
  refine primrec₂_of_code_step F hG fun a n ↦ ?_
  change G a ((List.range n).map fun k ↦ F a (ofNatDBPow2Term k)) =
    some (F a (ofNatDBPow2Term n))
  match n with
  | 0 => rw [ofNatDBPow2Term]; simp [G, F]
  | 1 => rw [ofNatDBPow2Term]; simp [G, F]
  | n + 2 =>
    have hlt : n / 6 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
    have h1 : (n / 6).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hlt
    have h2 : (n / 6).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hlt
    have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rw [ofNatDBPow2Term]
    rcases hmod with hr_eq | hr_eq | hr_eq | hr_eq | hr_eq | hr_eq <;>
      simp [G, hr_eq, hlt, h1, h2, F]

/-- Locally nameless formulas over `(ℝ, 0, 1, +, ×, >, 2^ℤ)` with nameless `.ex`. -/
inductive DBPow2Formula : Type
  | isPow2 : DBPow2Term → DBPow2Formula
  | eq : DBPow2Term → DBPow2Term → DBPow2Formula
  | gt : DBPow2Term → DBPow2Term → DBPow2Formula
  | not : DBPow2Formula → DBPow2Formula
  | and : DBPow2Formula → DBPow2Formula → DBPow2Formula
  | ex : DBPow2Formula → DBPow2Formula
  deriving DecidableEq, Repr

/-- Evaluates a `DBPow2Formula` at quantifier depth `k` under free `ρ` and level `xs`. -/
noncomputable def DBPow2Formula.eval (k : ℕ) (ρ xs : ℕ → ℝ) : DBPow2Formula → Prop
  | .isPow2 t => ∃ z : ℤ, iota z = t.eval ρ xs
  | .eq t₁ t₂ => t₁.eval ρ xs = t₂.eval ρ xs
  | .gt t₁ t₂ => t₂.eval ρ xs < t₁.eval ρ xs
  | .not φ => ¬ φ.eval k ρ xs
  | .and φ₁ φ₂ => φ₁.eval k ρ xs ∧ φ₂.eval k ρ xs
  | .ex φ => ∃ r : ℝ, φ.eval (k + 1) ρ (Function.update xs k r)

/-- Predicate stating that every de Bruijn level in `φ` is bounded by the enclosing depth `k`. -/
def DBPow2Formula.BoundLt : ℕ → DBPow2Formula → Prop
  | k, .isPow2 t => t.BoundLt k
  | k, .eq t₁ t₂ | k, .gt t₁ t₂ => t₁.BoundLt k ∧ t₂.BoundLt k
  | k, .not φ => φ.BoundLt k
  | k, .and φ₁ φ₂ => φ₁.BoundLt k ∧ φ₂.BoundLt k
  | k, .ex φ => φ.BoundLt (k + 1)

theorem DBPow2Formula.eval_congr_bound {φ : DBPow2Formula} {k : ℕ} (hb : φ.BoundLt k)
    (ρ : ℕ → ℝ) {xs₁ xs₂ : ℕ → ℝ} (hxs : ∀ l < k, xs₁ l = xs₂ l) :
    φ.eval k ρ xs₁ ↔ φ.eval k ρ xs₂ := by
  induction φ generalizing k xs₁ xs₂ with
  | isPow2 t => simp [DBPow2Formula.eval, DBPow2Term.eval_congr_bound hb ρ hxs]
  | eq t₁ t₂ =>
    simp [DBPow2Formula.eval, DBPow2Term.eval_congr_bound hb.1 ρ hxs,
      DBPow2Term.eval_congr_bound hb.2 ρ hxs]
  | gt t₁ t₂ =>
    simp [DBPow2Formula.eval, DBPow2Term.eval_congr_bound hb.1 ρ hxs,
      DBPow2Term.eval_congr_bound hb.2 ρ hxs]
  | not _ ih => exact not_congr (ih hb hxs)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hb.1 hxs) (ih₂ hb.2 hxs)
  | ex _ ih =>
    refine exists_congr fun r ↦ ih hb fun l hl ↦ ?_
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Function.update_of_ne hlk, hxs l (by omega)]

/-- Explicit bijection `DBPow2Formula → ℕ`. -/
def encodeDBPow2Formula : DBPow2Formula → ℕ
  | .isPow2 t => 6 * Encodable.encode t
  | .eq t₁ t₂ => 6 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 1
  | .gt t₁ t₂ => 6 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 2
  | .not φ => 6 * encodeDBPow2Formula φ + 3
  | .and φ₁ φ₂ => 6 * Nat.pair (encodeDBPow2Formula φ₁) (encodeDBPow2Formula φ₂) + 4
  | .ex φ => 6 * encodeDBPow2Formula φ + 5

/-- Inverse decoder `ℕ → DBPow2Formula`. -/
def ofNatDBPow2Formula (n : ℕ) : DBPow2Formula :=
  let p := n / 6
  if h0 : n % 6 = 0 then
    .isPow2 (Denumerable.ofNat DBPow2Term p)
  else
    have hp : p < n := div_lt_of_mod_ne_zero (by decide) h0
    match n % 6 with
    | 1 =>
      .eq (Denumerable.ofNat DBPow2Term p.unpair.1)
        (Denumerable.ofNat DBPow2Term p.unpair.2)
    | 2 =>
      .gt (Denumerable.ofNat DBPow2Term p.unpair.1)
        (Denumerable.ofNat DBPow2Term p.unpair.2)
    | 3 => .not (ofNatDBPow2Formula p)
    | 4 => .and (ofNatDBPow2Formula p.unpair.1) (ofNatDBPow2Formula p.unpair.2)
    | _ => .ex (ofNatDBPow2Formula p)
termination_by n
decreasing_by
  all_goals
    first
      | exact hp
      | exact (Nat.unpair_left_le _).trans_lt hp
      | exact (Nat.unpair_right_le _).trans_lt hp

@[simp]
theorem encodeDBPow2Formula_ofNatDBPow2Formula (n : ℕ) :
    encodeDBPow2Formula (ofNatDBPow2Formula n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n % 6 = 0
    · rw [ofNatDBPow2Formula]
      simp only [h0, ↓reduceDIte, encodeDBPow2Formula, Denumerable.encode_ofNat]
      omega
    · have hp : n / 6 < n := div_lt_of_mod_ne_zero (by decide) h0
      have h1 : (n / 6).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 6).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hp
      rw [ofNatDBPow2Formula]; simp only [h0, ↓reduceDIte]
      have hmod : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases hmod with hr | hr | hr | hr | hr <;>
        simp only [hr, encodeDBPow2Formula, Denumerable.encode_ofNat, ih _ hp, ih _ h1, ih _ h2,
          Nat.pair_unpair] <;> omega

@[simp]
theorem ofNatDBPow2Formula_encodeDBPow2Formula (φ : DBPow2Formula) :
    ofNatDBPow2Formula (encodeDBPow2Formula φ) = φ := by
  induction φ with
  | isPow2 t =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]
    simp only [Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 6)]
    exact congrArg DBPow2Formula.isPow2 (ofNatDBPow2Term_encodeDBPow2Term t)
  | eq t₁ t₂ =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]
    simp only [Nat.mul_add_mod, (by decide : 1 % 6 = 1), Nat.one_ne_zero, ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 6) (by decide : 1 < 6), Nat.unpair_pair]
    exact congrArg₂ DBPow2Formula.eq
      (ofNatDBPow2Term_encodeDBPow2Term t₁) (ofNatDBPow2Term_encodeDBPow2Term t₂)
  | gt t₁ t₂ =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]
    simp only [Nat.mul_add_mod, (by decide : 2 % 6 = 2), (by decide : (2 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 6) (by decide : 2 < 6), Nat.unpair_pair]
    exact congrArg₂ DBPow2Formula.gt
      (ofNatDBPow2Term_encodeDBPow2Term t₁) (ofNatDBPow2Term_encodeDBPow2Term t₂)
  | not _ ih =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]; simp [mul_add_div_self, ih]
  | and _ _ ih₁ ih₂ =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]; simp [mul_add_div_self, ih₁, ih₂]
  | ex _ ih =>
    rw [encodeDBPow2Formula, ofNatDBPow2Formula]; simp [mul_add_div_self, ih]

instance instDenumerableDBPow2Formula : Denumerable DBPow2Formula where
  encode := encodeDBPow2Formula
  decode n := some (ofNatDBPow2Formula n)
  encodek φ := congrArg some (ofNatDBPow2Formula_encodeDBPow2Formula φ)
  decode_inv n := ⟨ofNatDBPow2Formula n, rfl, encodeDBPow2Formula_ofNatDBPow2Formula n⟩

instance instPrimcodableDBPow2Formula : Primcodable DBPow2Formula :=
  Primcodable.ofDenumerable DBPow2Formula

theorem DBPow2Formula.primrec_isPow2 : Primrec DBPow2Formula.isPow2 :=
  primrec_encode_leaf 6 0 DBPow2Formula.isPow2 fun t ↦ by
    change 6 * Encodable.encode t = 6 * Encodable.encode t + 0
    omega

theorem DBPow2Formula.primrec₂_eq : Primrec₂ DBPow2Formula.eq :=
  primrec₂_encode_pair 6 1 DBPow2Formula.eq fun _ _ ↦ rfl

theorem DBPow2Formula.primrec₂_gt : Primrec₂ DBPow2Formula.gt :=
  primrec₂_encode_pair 6 2 DBPow2Formula.gt fun _ _ ↦ rfl

theorem DBPow2Formula.primrec_not : Primrec DBPow2Formula.not :=
  primrec_encode_leaf 6 3 DBPow2Formula.not fun _ ↦ rfl

theorem DBPow2Formula.primrec₂_and : Primrec₂ DBPow2Formula.and :=
  primrec₂_encode_pair 6 4 DBPow2Formula.and fun _ _ ↦ rfl

theorem DBPow2Formula.primrec_ex : Primrec DBPow2Formula.ex :=
  primrec_encode_leaf 6 5 DBPow2Formula.ex fun _ ↦ rfl

theorem DBPow2Formula.primrec₂_fold {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fisPow2 : α → DBPow2Term → σ} (hisPow2 : Primrec₂ fisPow2)
    {feq : α → DBPow2Term × DBPow2Term → σ} (heq : Primrec₂ feq)
    {fgt : α → DBPow2Term × DBPow2Term → σ} (hgt : Primrec₂ fgt)
    {fnot : α → σ → σ} (hnot : Primrec₂ fnot)
    {fand : α → σ × σ → σ} (hand : Primrec₂ fand)
    {fex : α → σ → σ} (hex : Primrec₂ fex) :
    Primrec₂ (fun (a : α) (φ : DBPow2Formula) ↦
      DBPow2Formula.rec (motive := fun _ ↦ σ)
        (fun t ↦ fisPow2 a t)
        (fun t₁ t₂ ↦ feq a (t₁, t₂))
        (fun t₁ t₂ ↦ fgt a (t₁, t₂))
        (fun _ r ↦ fnot a r)
        (fun _ _ r₁ r₂ ↦ fand a (r₁, r₂))
        (fun _ r ↦ fex a r) φ) := by
  let F (a : α) (φ : DBPow2Formula) : σ :=
    DBPow2Formula.rec (motive := fun _ ↦ σ)
      (fun t ↦ fisPow2 a t)
      (fun t₁ t₂ ↦ feq a (t₁, t₂))
      (fun t₁ t₂ ↦ fgt a (t₁, t₂))
      (fun _ r ↦ fnot a r)
      (fun _ _ r₁ r₂ ↦ fand a (r₁, r₂))
      (fun _ r ↦ fex a r) φ
  let decTermPair : ℕ → DBPow2Term × DBPow2Term := fun p ↦
    (Denumerable.ofNat DBPow2Term p.unpair.1, Denumerable.ofNat DBPow2Term p.unpair.2)
  have hdecPair : Primrec decTermPair :=
    Primrec.pair ((Primrec.ofNat DBPow2Term).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.ofNat DBPow2Term).comp (Primrec.snd.comp Primrec.unpair))
  let f0 : α → ℕ → σ := fun a p ↦ fisPow2 a (Denumerable.ofNat DBPow2Term p)
  have hf0 : Primrec₂ f0 := hisPow2.comp Primrec.fst ((Primrec.ofNat DBPow2Term).comp Primrec.snd)
  let f1 : α → ℕ → σ := fun a p ↦ feq a (decTermPair p)
  have hf1 : Primrec₂ f1 := heq.comp Primrec.fst (hdecPair.comp Primrec.snd)
  let f2 : α → ℕ → σ := fun a p ↦ fgt a (decTermPair p)
  have hf2 : Primrec₂ f2 := hgt.comp Primrec.fst (hdecPair.comp Primrec.snd)
  let G (a : α) (L : List σ) : Option σ :=
    let n := L.length
    let p := n / 6
    let r := n % 6
    if r = 0 then stepLeaf f0 (a, L) p
    else if r = 1 then stepLeaf f1 (a, L) p
    else if r = 2 then stepLeaf f2 (a, L) p
    else if r = 3 then stepUnary fnot (a, L) p
    else if r = 4 then stepBinary fand (a, L) p
    else stepUnary fex (a, L) p
  have hn : Primrec fun x : α × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hp : Primrec fun x : α × List σ ↦ x.2.length / 6 := Primrec.nat_div.comp hn (Primrec.const 6)
  have hr : Primrec fun x : α × List σ ↦ x.2.length % 6 := Primrec.nat_mod.comp hn (Primrec.const 6)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_stepLeaf hf0 hp)
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stepLeaf hf1 hp)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stepLeaf hf2 hp)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_stepUnary hnot hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) (primrec_stepBinary hand hp)
              (primrec_stepUnary hex hp)))))
  refine primrec₂_of_code_step F hG fun a n ↦ ?_
  change G a ((List.range n).map fun k ↦ F a (ofNatDBPow2Formula k)) =
    some (F a (ofNatDBPow2Formula n))
  by_cases h0 : n % 6 = 0
  · rw [ofNatDBPow2Formula]; simp [G, h0, F, f0]
  · have hlt : n / 6 < n := div_lt_of_mod_ne_zero (by decide) h0
    have h1 : (n / 6).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hlt
    have h2 : (n / 6).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hlt
    have hmod : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rw [ofNatDBPow2Formula]
    rcases hmod with hm | hm | hm | hm | hm <;>
      simp [G, hm, hlt, h1, h2, F, f1, f2, decTermPair]

/-- Binds free variable `v` to de Bruijn level `0` while shifting existing levels up by `1`. -/
def bindDBTerm (v : ℕ) : DBPow2Term → DBPow2Term
  | .fvar w => if w = v then .bvar 0 else .fvar w
  | .bvar l => .bvar (l + 1)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (bindDBTerm v t₁) (bindDBTerm v t₂)
  | .sub t₁ t₂ => .sub (bindDBTerm v t₁) (bindDBTerm v t₂)
  | .mul t₁ t₂ => .mul (bindDBTerm v t₁) (bindDBTerm v t₂)
  | .neg t => .neg (bindDBTerm v t)

theorem primrec₂_bindDBTerm : Primrec₂ bindDBTerm := by
  have hfvar : Primrec₂ fun (v : ℕ) (w : ℕ) ↦ if w = v then DBPow2Term.bvar 0 else .fvar w :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst)
      (Primrec.const (DBPow2Term.bvar 0)) (DBPow2Term.primrec_fvar.comp Primrec.snd)).to₂
  have hbvar : Primrec₂ fun (_ : ℕ) (l : ℕ) ↦ DBPow2Term.bvar (l + 1) :=
    (DBPow2Term.primrec_bvar.comp (Primrec.succ.comp Primrec.snd)).to₂
  have hadd : Primrec₂ fun (_ : ℕ) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.add p.1 p.2 :=
    (DBPow2Term.primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hsub : Primrec₂ fun (_ : ℕ) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.sub p.1 p.2 :=
    (DBPow2Term.primrec₂_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hmul : Primrec₂ fun (_ : ℕ) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.mul p.1 p.2 :=
    (DBPow2Term.primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hneg : Primrec₂ fun (_ : ℕ) (r : DBPow2Term) ↦ DBPow2Term.neg r :=
    (DBPow2Term.primrec_neg.comp Primrec.snd).to₂
  refine (DBPow2Term.primrec₂_fold hfvar hbvar
    (Primrec.const DBPow2Term.zero) (Primrec.const DBPow2Term.one)
    hadd hsub hmul hneg).of_eq fun v t ↦ ?_
  induction t <;> simp_all [bindDBTerm]

/-- Binds free variable `v` to outermost level `0` in a `DBPow2Formula`. -/
def bindDBFormula (v : ℕ) : DBPow2Formula → DBPow2Formula
  | .isPow2 t => .isPow2 (bindDBTerm v t)
  | .eq t₁ t₂ => .eq (bindDBTerm v t₁) (bindDBTerm v t₂)
  | .gt t₁ t₂ => .gt (bindDBTerm v t₁) (bindDBTerm v t₂)
  | .not φ => .not (bindDBFormula v φ)
  | .and φ₁ φ₂ => .and (bindDBFormula v φ₁) (bindDBFormula v φ₂)
  | .ex φ => .ex (bindDBFormula v φ)

theorem primrec₂_bindDBFormula : Primrec₂ bindDBFormula := by
  have his : Primrec₂ fun (v : ℕ) (t : DBPow2Term) ↦ DBPow2Formula.isPow2 (bindDBTerm v t) :=
    (DBPow2Formula.primrec_isPow2.comp primrec₂_bindDBTerm).to₂
  have heq : Primrec₂ fun (v : ℕ) (p : DBPow2Term × DBPow2Term) ↦
      DBPow2Formula.eq (bindDBTerm v p.1) (bindDBTerm v p.2) :=
    (DBPow2Formula.primrec₂_eq.comp
      (primrec₂_bindDBTerm.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec₂_bindDBTerm.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  have hgt : Primrec₂ fun (v : ℕ) (p : DBPow2Term × DBPow2Term) ↦
      DBPow2Formula.gt (bindDBTerm v p.1) (bindDBTerm v p.2) :=
    (DBPow2Formula.primrec₂_gt.comp
      (primrec₂_bindDBTerm.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (primrec₂_bindDBTerm.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  have hnot : Primrec₂ fun (_ : ℕ) (r : DBPow2Formula) ↦ DBPow2Formula.not r :=
    (DBPow2Formula.primrec_not.comp Primrec.snd).to₂
  have hand : Primrec₂ fun (_ : ℕ) (p : DBPow2Formula × DBPow2Formula) ↦
      DBPow2Formula.and p.1 p.2 :=
    (DBPow2Formula.primrec₂_and.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hex : Primrec₂ fun (_ : ℕ) (r : DBPow2Formula) ↦ DBPow2Formula.ex r :=
    (DBPow2Formula.primrec_ex.comp Primrec.snd).to₂
  refine (DBPow2Formula.primrec₂_fold his heq hgt hnot hand hex).of_eq fun v φ ↦ ?_
  induction φ <;> simp_all [bindDBFormula]

private def consReal (r : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ
  | 0 => r
  | l + 1 => xs l

private lemma update_consReal_succ (r s : ℝ) (xs : ℕ → ℝ) (k : ℕ) :
    Function.update (consReal r xs) (k + 1) s = consReal r (Function.update xs k s) := by
  ext j
  cases j with
  | zero => simp [consReal]
  | succ l =>
    by_cases hlk : l = k
    · subst hlk; simp [consReal]
    · simp [consReal, hlk]

private lemma bindDBTerm_boundLt {k : ℕ} {t : DBPow2Term} (v : ℕ) (hb : t.BoundLt k) :
    (bindDBTerm v t).BoundLt (k + 1) := by
  induction t with
  | fvar w => dsimp [bindDBTerm]; split_ifs <;> simp [DBPow2Term.BoundLt]
  | bvar l => exact Nat.succ_lt_succ hb
  | zero | one => trivial
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | neg _ ih => exact ih hb

private lemma bindDBTerm_eval (v : ℕ) (t : DBPow2Term) (ρ xs : ℕ → ℝ) (r : ℝ) :
    (bindDBTerm v t).eval ρ (consReal r xs) = t.eval (Function.update ρ v r) xs := by
  induction t with
  | fvar w =>
    dsimp [bindDBTerm]
    by_cases hwv : w = v
    · subst hwv; simp [DBPow2Term.eval, consReal]
    · simp [hwv, DBPow2Term.eval]
  | bvar l => rfl
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    simp [bindDBTerm, DBPow2Term.eval, ih₁, ih₂]
  | neg _ ih => simp [bindDBTerm, DBPow2Term.eval, ih]

private lemma bindDBFormula_boundLt {φ : DBPow2Formula} {k : ℕ} (v : ℕ) (hb : φ.BoundLt k) :
    (bindDBFormula v φ).BoundLt (k + 1) := by
  induction φ generalizing k with
  | isPow2 t => exact bindDBTerm_boundLt v hb
  | eq _ _ | gt _ _ => exact ⟨bindDBTerm_boundLt v hb.1, bindDBTerm_boundLt v hb.2⟩
  | not _ ih => exact ih hb
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hb.1, ih₂ hb.2⟩
  | ex _ ih => exact ih hb

private lemma bindDBFormula_eval (v : ℕ) (φ : DBPow2Formula) (k : ℕ) (ρ xs : ℕ → ℝ) (r : ℝ) :
    (bindDBFormula v φ).eval (k + 1) ρ (consReal r xs) ↔
      φ.eval k (Function.update ρ v r) xs := by
  induction φ generalizing k xs with
  | isPow2 t => simp [bindDBFormula, DBPow2Formula.eval, bindDBTerm_eval]
  | eq _ _ => simp [bindDBFormula, DBPow2Formula.eval, bindDBTerm_eval]
  | gt _ _ => simp [bindDBFormula, DBPow2Formula.eval, bindDBTerm_eval]
  | not _ ih => exact not_congr (ih k xs)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ k xs) (ih₂ k xs)
  | ex _ ih =>
    simp only [bindDBFormula, DBPow2Formula.eval, update_consReal_succ]
    exact exists_congr fun s ↦ ih (k + 1) (Function.update xs k s)

/-- Converts a `RealPow2Term` into a locally nameless `DBPow2Term` (all variables free). -/
def toDBTerm : RealPow2Term → DBPow2Term
  | .var w => .fvar w
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (toDBTerm t₁) (toDBTerm t₂)
  | .sub t₁ t₂ => .sub (toDBTerm t₁) (toDBTerm t₂)
  | .mul t₁ t₂ => .mul (toDBTerm t₁) (toDBTerm t₂)
  | .neg t => .neg (toDBTerm t)

theorem primrec_toDBTerm : Primrec toDBTerm := by
  have hfvar : Primrec₂ fun (_ : Unit) (w : ℕ) ↦ DBPow2Term.fvar w :=
    (DBPow2Term.primrec_fvar.comp Primrec.snd).to₂
  have hadd : Primrec₂ fun (_ : Unit) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.add p.1 p.2 :=
    (DBPow2Term.primrec₂_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hsub : Primrec₂ fun (_ : Unit) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.sub p.1 p.2 :=
    (DBPow2Term.primrec₂_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hmul : Primrec₂ fun (_ : Unit) (p : DBPow2Term × DBPow2Term) ↦ DBPow2Term.mul p.1 p.2 :=
    (DBPow2Term.primrec₂_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hneg : Primrec₂ fun (_ : Unit) (r : DBPow2Term) ↦ DBPow2Term.neg r :=
    (DBPow2Term.primrec_neg.comp Primrec.snd).to₂
  have h2 := RealPow2Term.primrec₂_fold (α := Unit) hfvar
    (Primrec.const DBPow2Term.zero) (Primrec.const DBPow2Term.one)
    hadd hsub hmul hneg
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun t ↦ ?_
  induction t <;> simp_all [toDBTerm]

private lemma toDBTerm_boundLt (t : RealPow2Term) : (toDBTerm t).BoundLt 0 := by
  induction t with
  | var _ | zero | one => trivial
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | neg _ ih => exact ih

private lemma toDBTerm_eval (t : RealPow2Term) (ρ xs : ℕ → ℝ) :
    (toDBTerm t).eval ρ xs = t.eval ρ := by
  induction t <;> simp_all [toDBTerm, DBPow2Term.eval]

/-- Converts a `RealPow2Formula` into a locally nameless `DBPow2Formula`. -/
def toDBFormula : RealPow2Formula → DBPow2Formula
  | .isPow2 t => .isPow2 (toDBTerm t)
  | .eq t₁ t₂ => .eq (toDBTerm t₁) (toDBTerm t₂)
  | .gt t₁ t₂ => .gt (toDBTerm t₁) (toDBTerm t₂)
  | .not ψ => .not (toDBFormula ψ)
  | .and ψ₁ ψ₂ => .and (toDBFormula ψ₁) (toDBFormula ψ₂)
  | .existsReal v ψ => .ex (bindDBFormula v (toDBFormula ψ))

theorem primrec_toDBFormula : Primrec toDBFormula := by
  have his : Primrec₂ fun (_ : Unit) (t : RealPow2Term) ↦ DBPow2Formula.isPow2 (toDBTerm t) :=
    (DBPow2Formula.primrec_isPow2.comp (primrec_toDBTerm.comp Primrec.snd)).to₂
  have heq : Primrec₂ fun (_ : Unit) (p : RealPow2Term × RealPow2Term) ↦
      DBPow2Formula.eq (toDBTerm p.1) (toDBTerm p.2) :=
    (DBPow2Formula.primrec₂_eq.comp (primrec_toDBTerm.comp (Primrec.fst.comp Primrec.snd))
      (primrec_toDBTerm.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hgt : Primrec₂ fun (_ : Unit) (p : RealPow2Term × RealPow2Term) ↦
      DBPow2Formula.gt (toDBTerm p.1) (toDBTerm p.2) :=
    (DBPow2Formula.primrec₂_gt.comp (primrec_toDBTerm.comp (Primrec.fst.comp Primrec.snd))
      (primrec_toDBTerm.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hnot : Primrec₂ fun (_ : Unit) (r : DBPow2Formula) ↦ DBPow2Formula.not r :=
    (DBPow2Formula.primrec_not.comp Primrec.snd).to₂
  have hand : Primrec₂ fun (_ : Unit) (p : DBPow2Formula × DBPow2Formula) ↦
      DBPow2Formula.and p.1 p.2 :=
    (DBPow2Formula.primrec₂_and.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hex : Primrec₂ fun (_ : Unit) (p : ℕ × DBPow2Formula) ↦
      DBPow2Formula.ex (bindDBFormula p.1 p.2) :=
    (DBPow2Formula.primrec_ex.comp
      (primrec₂_bindDBFormula.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂
  have h2 := RealPow2Formula.primrec₂_fold (α := Unit) his heq hgt hnot hand hex
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun ψ ↦ ?_
  induction ψ <;> simp_all [toDBFormula]

private lemma toDBFormula_boundLt (ψ : RealPow2Formula) : (toDBFormula ψ).BoundLt 0 := by
  induction ψ with
  | isPow2 t => exact toDBTerm_boundLt t
  | eq t₁ t₂ | gt t₁ t₂ => exact ⟨toDBTerm_boundLt t₁, toDBTerm_boundLt t₂⟩
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | existsReal v _ ih => exact bindDBFormula_boundLt v ih

private lemma toDBFormula_eval (ψ : RealPow2Formula) (ρ xs : ℕ → ℝ) :
    (toDBFormula ψ).eval 0 ρ xs ↔ ψ.eval ρ := by
  induction ψ generalizing ρ xs with
  | isPow2 t => simp [toDBFormula, DBPow2Formula.eval, toDBTerm_eval]
  | eq t₁ t₂ => simp [toDBFormula, DBPow2Formula.eval, toDBTerm_eval]
  | gt t₁ t₂ => simp [toDBFormula, DBPow2Formula.eval, toDBTerm_eval]
  | not _ ih => exact not_congr (ih ρ xs)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ ρ xs) (ih₂ ρ xs)
  | existsReal v sub ih =>
    change (∃ r : ℝ, (bindDBFormula v (toDBFormula sub)).eval 1 ρ (Function.update xs 0 r)) ↔
      ∃ r : ℝ, sub.eval (Function.update ρ v r)
    refine exists_congr fun r ↦ ?_
    have hcongr : (bindDBFormula v (toDBFormula sub)).eval 1 ρ (Function.update xs 0 r) ↔
        (bindDBFormula v (toDBFormula sub)).eval 1 ρ (consReal r xs) :=
      DBPow2Formula.eval_congr_bound (bindDBFormula_boundLt v (toDBFormula_boundLt sub)) ρ
        fun l hl ↦ by
          have hl0 : l = 0 := by omega
          subst hl0; simp [consReal]
    exact hcongr.trans ((bindDBFormula_eval v (toDBFormula sub) 0 ρ xs r).trans
      (ih (Function.update ρ v r) xs))

end LocallyNameless

/-! ### 2. Compilation to `Language.orderedRingUnary.Sentence` and Van den Dries Transfer -/

section FirstOrderCompilation

/-- Default real valuation mapping free variables to `0` when `oddOne = false`, and mapping odd
variables `2 * k + 1` to `1` and even variables `2 * k` to `0` when `oddOne = true`. -/
def defaultPow2Valuation (oddOne : Bool) (w : ℕ) : ℝ :=
  if oddOne && decide (w % 2 = 1) then 1 else 0

@[simp]
theorem defaultPow2Valuation_apply (oddOne : Bool) (w : ℕ) :
    defaultPow2Valuation oddOne w = if oddOne && decide (w % 2 = 1) then 1 else 0 :=
  rfl

/-- Compiles a locally nameless `DBPow2Term` into a first-order `orderedRingUnary.Term`. -/
def toFOTerm (oddOne : Bool) (k : ℕ) :
    DBPow2Term → Language.orderedRingUnary.Term (Empty ⊕ Fin k)
  | .fvar w => if oddOne && decide (w % 2 = 1) then oneTerm _ else zeroTerm _
  | .bvar l => if hl : l < k then &(⟨l, hl⟩ : Fin k) else zeroTerm _
  | .zero => zeroTerm _
  | .one => oneTerm _
  | .add t₁ t₂ => addTerm (toFOTerm oddOne k t₁) (toFOTerm oddOne k t₂)
  | .sub t₁ t₂ => subTerm (toFOTerm oddOne k t₁) (toFOTerm oddOne k t₂)
  | .mul t₁ t₂ => mulTerm (toFOTerm oddOne k t₁) (toFOTerm oddOne k t₂)
  | .neg t => negTerm (toFOTerm oddOne k t)

/-- Computes the Gödel natural-number code of `toFOTerm oddOne k t` directly on `DBPow2Term`. -/
def codeOfDBTerm (oddOne : Bool) : DBPow2Term → ℕ
  | .fvar w => if oddOne && decide (w % 2 = 1) then oneTermCode else zeroTermCode
  | .bvar l => varCode (2 * l + 1)
  | .zero => zeroTermCode
  | .one => oneTermCode
  | .add t₁ t₂ => addTermCode (codeOfDBTerm oddOne t₁) (codeOfDBTerm oddOne t₂)
  | .sub t₁ t₂ => subTermCode (codeOfDBTerm oddOne t₁) (codeOfDBTerm oddOne t₂)
  | .mul t₁ t₂ => mulTermCode (codeOfDBTerm oddOne t₁) (codeOfDBTerm oddOne t₂)
  | .neg t => negTermCode (codeOfDBTerm oddOne t)

private lemma primrec_codeOfDBTerm (oddOne : Bool) : Primrec (codeOfDBTerm oddOne) := by
  have hfvar : Primrec₂ fun (_ : Unit) (w : ℕ) ↦
      if oddOne && decide (w % 2 = 1) then oneTermCode else zeroTermCode :=
    (Primrec.cond
      (Primrec.and.comp (Primrec.const oddOne)
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))
          (Primrec.const 1)))
      (Primrec.const oneTermCode) (Primrec.const zeroTermCode)).to₂.of_eq fun _ w ↦ by
      cases oddOne <;> by_cases h : w % 2 = 1 <;> simp [h]
  have hbvar : Primrec₂ fun (_ : Unit) (l : ℕ) ↦ varCode (2 * l + 1) :=
    (primrec_varCode.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))).to₂
  have hadd : Primrec₂ fun (_ : Unit) (p : ℕ × ℕ) ↦ addTermCode p.1 p.2 :=
    (primrec₂_addTermCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hsub : Primrec₂ fun (_ : Unit) (p : ℕ × ℕ) ↦ subTermCode p.1 p.2 :=
    (primrec₂_subTermCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hmul : Primrec₂ fun (_ : Unit) (p : ℕ × ℕ) ↦ mulTermCode p.1 p.2 :=
    (primrec₂_mulTermCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hneg : Primrec₂ fun (_ : Unit) (r : ℕ) ↦ negTermCode r :=
    (primrec_negTermCode.comp Primrec.snd).to₂
  have h2 := DBPow2Term.primrec₂_fold (α := Unit) hfvar hbvar
    (Primrec.const zeroTermCode) (Primrec.const oneTermCode)
    hadd hsub hmul hneg
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun t ↦ ?_
  induction t <;> simp_all [codeOfDBTerm]

private lemma encodeTerm_toFOTerm (oddOne : Bool) {k : ℕ} {t : DBPow2Term} (hb : t.BoundLt k) :
    encodeTerm (toFOTerm oddOne k t) = codeOfDBTerm oddOne t := by
  induction t with
  | fvar w =>
    dsimp [toFOTerm, codeOfDBTerm]
    split_ifs <;> simp
  | bvar l =>
    have hl : l < k := hb
    simp only [toFOTerm, hl, ↓reduceDIte, codeOfDBTerm]
    rfl
  | zero | one => simp [toFOTerm, codeOfDBTerm]
  | add _ _ ih₁ ih₂ => simp [toFOTerm, codeOfDBTerm, ih₁ hb.1, ih₂ hb.2]
  | sub _ _ ih₁ ih₂ => simp [toFOTerm, codeOfDBTerm, ih₁ hb.1, ih₂ hb.2]
  | mul _ _ ih₁ ih₂ => simp [toFOTerm, codeOfDBTerm, ih₁ hb.1, ih₂ hb.2]
  | neg _ ih => simp [toFOTerm, codeOfDBTerm, ih hb]

private lemma realize_toFOTerm (oddOne : Bool) {k : ℕ} {t : DBPow2Term} (hb : t.BoundLt k)
    (v : Empty → ℝ) (xs : Fin k → ℝ) (xsNat : ℕ → ℝ) (hxs : ∀ i : Fin k, xs i = xsNat i.val) :
    @Term.realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set) _
      (Sum.elim v xs) (toFOTerm oddOne k t) =
      t.eval (defaultPow2Valuation oddOne) xsNat := by
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  induction t with
  | fvar w =>
    dsimp [toFOTerm, DBPow2Term.eval, defaultPow2Valuation]
    split_ifs <;> simp
  | bvar l =>
    have hl : l < k := hb
    simp only [toFOTerm, hl, ↓reduceDIte, DBPow2Term.eval]
    exact hxs ⟨l, hl⟩
  | zero | one => simp [toFOTerm, DBPow2Term.eval]
  | add _ _ ih₁ ih₂ => simp [toFOTerm, DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | sub _ _ ih₁ ih₂ => simp [toFOTerm, DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | mul _ _ ih₁ ih₂ => simp [toFOTerm, DBPow2Term.eval, ih₁ hb.1, ih₂ hb.2]
  | neg _ ih => simp [toFOTerm, DBPow2Term.eval, ih hb]

/-- Compiles a `DBPow2Formula` into a first-order `orderedRingUnary.BoundedFormula`. -/
def toFOFormula (oddOne : Bool) :
    ∀ (k : ℕ), DBPow2Formula → Language.orderedRingUnary.BoundedFormula Empty k
  | k, .isPow2 t => predFormula (toFOTerm oddOne k t)
  | k, .eq t₁ t₂ => (toFOTerm oddOne k t₁).bdEqual (toFOTerm oddOne k t₂)
  | k, .gt t₁ t₂ => (leFormula (toFOTerm oddOne k t₁) (toFOTerm oddOne k t₂)).not
  | k, .not φ => (toFOFormula oddOne k φ).not
  | k, .and φ₁ φ₂ => toFOFormula oddOne k φ₁ ⊓ toFOFormula oddOne k φ₂
  | k, .ex φ => (toFOFormula oddOne (k + 1) φ).ex

/-- Computes the Gödel natural-number code of `toFOFormula oddOne k φ` directly. -/
def codeOfDBFormula (oddOne : Bool) : DBPow2Formula → ℕ
  | .isPow2 t => predFormulaCode (codeOfDBTerm oddOne t)
  | .eq t₁ t₂ => equalCode (codeOfDBTerm oddOne t₁) (codeOfDBTerm oddOne t₂)
  | .gt t₁ t₂ => negCode (leFormulaCode (codeOfDBTerm oddOne t₁) (codeOfDBTerm oddOne t₂))
  | .not φ => negCode (codeOfDBFormula oddOne φ)
  | .and φ₁ φ₂ => andCode (codeOfDBFormula oddOne φ₁) (codeOfDBFormula oddOne φ₂)
  | .ex φ => exCode (codeOfDBFormula oddOne φ)

private lemma primrec_codeOfDBFormula (oddOne : Bool) : Primrec (codeOfDBFormula oddOne) := by
  have his : Primrec₂ fun (_ : Unit) (t : DBPow2Term) ↦
      predFormulaCode (codeOfDBTerm oddOne t) :=
    (primrec_predFormulaCode.comp ((primrec_codeOfDBTerm oddOne).comp Primrec.snd)).to₂
  have heq : Primrec₂ fun (_ : Unit) (p : DBPow2Term × DBPow2Term) ↦
      equalCode (codeOfDBTerm oddOne p.1) (codeOfDBTerm oddOne p.2) :=
    (primrec₂_equalCode.comp
      ((primrec_codeOfDBTerm oddOne).comp (Primrec.fst.comp Primrec.snd))
      ((primrec_codeOfDBTerm oddOne).comp (Primrec.snd.comp Primrec.snd))).to₂
  have hgt : Primrec₂ fun (_ : Unit) (p : DBPow2Term × DBPow2Term) ↦
      negCode (leFormulaCode (codeOfDBTerm oddOne p.1) (codeOfDBTerm oddOne p.2)) :=
    (primrec_negCode.comp
      (primrec₂_leFormulaCode.comp
        ((primrec_codeOfDBTerm oddOne).comp (Primrec.fst.comp Primrec.snd))
        ((primrec_codeOfDBTerm oddOne).comp (Primrec.snd.comp Primrec.snd)))).to₂
  have hnot : Primrec₂ fun (_ : Unit) (r : ℕ) ↦ negCode r :=
    (primrec_negCode.comp Primrec.snd).to₂
  have hand : Primrec₂ fun (_ : Unit) (p : ℕ × ℕ) ↦ andCode p.1 p.2 :=
    (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hex : Primrec₂ fun (_ : Unit) (r : ℕ) ↦ exCode r :=
    (primrec_exCode.comp Primrec.snd).to₂
  have h2 := DBPow2Formula.primrec₂_fold (α := Unit) his heq hgt hnot hand hex
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun φ ↦ ?_
  induction φ <;> simp_all [codeOfDBFormula]

private lemma encodeBoundedFormula_toFOFormula (oddOne : Bool) {φ : DBPow2Formula} {k : ℕ}
    (hb : φ.BoundLt k) :
    encodeBoundedFormula (toFOFormula oddOne k φ) = codeOfDBFormula oddOne φ := by
  induction φ generalizing k with
  | isPow2 t => simp [toFOFormula, codeOfDBFormula, encodeTerm_toFOTerm oddOne hb]
  | eq _ _ =>
    simp [toFOFormula, codeOfDBFormula, encodeTerm_toFOTerm oddOne hb.1,
      encodeTerm_toFOTerm oddOne hb.2]
  | gt _ _ =>
    simp [toFOFormula, codeOfDBFormula, encodeTerm_toFOTerm oddOne hb.1,
      encodeTerm_toFOTerm oddOne hb.2]
  | not _ ih => simp [toFOFormula, codeOfDBFormula, ih hb]
  | and _ _ ih₁ ih₂ => simp [toFOFormula, codeOfDBFormula, ih₁ hb.1, ih₂ hb.2]
  | ex _ ih => simp [toFOFormula, codeOfDBFormula, ih hb]

private lemma realize_toFOFormula (oddOne : Bool) {φ : DBPow2Formula} {k : ℕ} (hb : φ.BoundLt k)
    (v : Empty → ℝ) (xs : Fin k → ℝ) (xsNat : ℕ → ℝ) (hxs : ∀ i : Fin k, xs i = xsNat i.val) :
    @BoundedFormula.Realize Language.orderedRingUnary ℝ (unaryExpansionStructure ℝ realPow2Set)
      Empty k (toFOFormula oddOne k φ) v xs ↔
      φ.eval k (defaultPow2Valuation oddOne) xsNat := by
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  induction φ generalizing k xsNat with
  | isPow2 t =>
    simp only [toFOFormula, realize_predFormula, realize_toFOTerm oddOne hb v xs xsNat hxs,
      mem_realPow2Set_iff, DBPow2Formula.eval, iota_def]
    exact exists_congr fun z ↦ eq_comm
  | eq t₁ t₂ =>
    simp [toFOFormula, realize_toFOTerm oddOne hb.1 v xs xsNat hxs,
      realize_toFOTerm oddOne hb.2 v xs xsNat hxs, DBPow2Formula.eval]
  | gt t₁ t₂ =>
    simp only [toFOFormula, BoundedFormula.realize_not, realize_leFormula,
      realize_toFOTerm oddOne hb.1 v xs xsNat hxs, realize_toFOTerm oddOne hb.2 v xs xsNat hxs,
      DBPow2Formula.eval, not_le]
  | not _ ih =>
    simp only [toFOFormula, BoundedFormula.realize_not, DBPow2Formula.eval]
    exact not_congr (ih hb xs xsNat hxs)
  | and _ _ ih₁ ih₂ =>
    simp only [toFOFormula, BoundedFormula.realize_inf, DBPow2Formula.eval]
    exact and_congr (ih₁ hb.1 xs xsNat hxs) (ih₂ hb.2 xs xsNat hxs)
  | ex _ ih =>
    simp only [toFOFormula, BoundedFormula.realize_ex, DBPow2Formula.eval]
    refine exists_congr fun r ↦ ih hb (Fin.snoc xs r) (Function.update xsNat k r) fun j ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · have hne : i.val ≠ k := ne_of_lt i.isLt
      simp [Fin.snoc_castSucc, hne, hxs i]

/-- Compiles `ψ : RealPow2Formula` into a closed `Language.orderedRingUnary.Sentence`. -/
def toFOSentence (oddOne : Bool) (ψ : RealPow2Formula) : Language.orderedRingUnary.Sentence :=
  toFOFormula oddOne 0 (toDBFormula ψ)

/-- Computes the Gödel code of `toFOSentence oddOne ψ` directly on `RealPow2Formula`. -/
def codeOfRealPow2Formula (oddOne : Bool) (ψ : RealPow2Formula) : ℕ :=
  codeOfDBFormula oddOne (toDBFormula ψ)

theorem primrec_codeOfRealPow2Formula (oddOne : Bool) : Primrec (codeOfRealPow2Formula oddOne) :=
  ((primrec_codeOfDBFormula oddOne).comp primrec_toDBFormula).of_eq fun _ ↦ rfl

theorem encodeSentence_toFOSentence (oddOne : Bool) (ψ : RealPow2Formula) :
    encodeSentence (toFOSentence oddOne ψ) = codeOfRealPow2Formula oddOne ψ :=
  encodeBoundedFormula_toFOFormula oddOne (toDBFormula_boundLt ψ)

/-- Exact semantic equivalence between `RealPow2Formula.eval` and membership in
`completeTheoryWithPred ℝ realPow2Set`. -/
theorem realPow2_eval_iff_mem_completeTheory (oddOne : Bool) (ψ : RealPow2Formula) :
    ψ.eval (defaultPow2Valuation oddOne) ↔
      toFOSentence oddOne ψ ∈ completeTheoryWithPred ℝ realPow2Set := by
  rw [mem_completeTheoryWithPred_iff]
  let _ : Language.orderedRingUnary.Structure ℝ := unaryExpansionStructure ℝ realPow2Set
  have hfo := realize_toFOFormula oddOne (toDBFormula_boundLt ψ) Empty.elim Fin.elim0 (fun _ ↦ 0)
    (fun i ↦ Fin.elim0 i)
  have hdb := toDBFormula_eval ψ (defaultPow2Valuation oddOne) (fun _ ↦ 0)
  exact hdb.symm.trans (by
    simpa [Sentence.Realize, Formula.Realize, toFOSentence, Subsingleton.elim _ Empty.elim,
      Subsingleton.elim _ Fin.elim0] using hfo.symm)

/-- Decidability of `RealPow2Formula` under `defaultPow2Valuation oddOne`, deduced from
van den Dries's (1985) decidability theorem (`vanDenDries_completeTheory_real_pow2_isDecidable`). -/
theorem computablePred_realPow2_eval_default (oddOne : Bool) :
    ComputablePred fun ψ : RealPow2Formula ↦ ψ.eval (defaultPow2Valuation oddOne) := by
  have hcodes : ComputablePred
      (theoryCodes Language.orderedRingUnary (completeTheoryWithPred ℝ realPow2Set)) :=
    (completeTheoryWithPred_isDeductivelyClosed ℝ realPow2Set).isDecidable_iff.mp
      vanDenDries_completeTheory_real_pow2_isDecidable
  have hpull : ComputablePred fun ψ : RealPow2Formula ↦
      theoryCodes Language.orderedRingUnary (completeTheoryWithPred ℝ realPow2Set)
        (codeOfRealPow2Formula oddOne ψ) := by
    classical
    exact Computable.computablePred
      (hcodes.decide.comp (primrec_codeOfRealPow2Formula oddOne).to_comp)
  refine hpull.of_eq fun ψ ↦ ?_
  rw [← encodeSentence_toFOSentence oddOne ψ, theoryCodes_encodeSentence_iff,
    ← realPow2_eval_iff_mem_completeTheory oddOne ψ]

end FirstOrderCompilation

end Papers.arxiv_1608_05787
