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

public import Papers.arxiv_1608_05787.Language
public import Mathlib.Computability.Primrec.List

/-!
# Gödel Coding Helpers and `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)` Syntax

Provides:
1. Generic modulo-tag `Denumerable` / `Primcodable` bijection and strong-recursion combinators
   (`mul_add_div_self`, `tagCode`, `primrec_encode_leaf`, `primrec₂_encode_pair`, `stepLeaf`,
   `stepUnary`, `stepIdxUnary`, `stepBinary`, `primrec₂_of_code_step`, `removeVar`).
2. Countable single-sorted first-order syntax `RealPow2Term` and `RealPow2Formula` over
   `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)` with `Denumerable`/`Primcodable` instances, structural folds,
   derived connectives (`or`, `imp`, `le`, `lt`), and closed-sentence invariance, used as the
   decidable target of Theorem 6.2(a) (`t:Eike`, `lmcs_final.tex` lines 2466–2536).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Generic Modulo-Tag Bijection and Primitive-Recursion Combinators -/

section CodingHelpers

theorem div_lt_of_mod_ne_zero {n m : ℕ} (hm : 2 ≤ m) (hmod : n % m ≠ 0) : n / m < n := by
  have h1 : 0 < n % m := Nat.pos_of_ne_zero hmod
  have h2 : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have h3 : 1 * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right (n / m) (by omega)
  omega

theorem mul_add_div_self {m p r : ℕ} (hm : 0 < m) (hr : r < m) : (m * p + r) / m = p := by
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]

/-- Linear constructor tag encoding `m * p + r`. -/
def tagCode (m r p : ℕ) : ℕ := m * p + r

theorem primrec_tagCode (m r : ℕ) : Primrec (tagCode m r) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const m) Primrec.id) (Primrec.const r)

theorem primrec_encode_leaf {α τ : Type*} [Primcodable α] [Denumerable τ]
    (m r : ℕ) (c : α → τ) (hc : ∀ a, Encodable.encode (c a) = m * Encodable.encode a + r) :
    Primrec c :=
  Primrec.encode_iff.mp <| ((primrec_tagCode m r).comp Primrec.encode).of_eq fun a ↦ (hc a).symm

theorem primrec₂_encode_pair {α β τ : Type*} [Primcodable α] [Primcodable β] [Denumerable τ]
    (m r : ℕ) (c : α → β → τ)
    (hc : ∀ a b,
      Encodable.encode (c a b) = m * Nat.pair (Encodable.encode a) (Encodable.encode b) + r) :
    Primrec₂ c :=
  Primrec.encode_iff.mp <|
    ((primrec_tagCode m r).comp
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨a, b⟩ ↦ (hc a b).symm

/-- Strong-recursion step helper for a leaf constructor with `ℕ` payload. -/
@[simp] def stepLeaf {α σ : Type*} (f : α → ℕ → σ) (x : α × List σ) (p : ℕ) : Option σ :=
  some (f x.1 p)

theorem primrec_stepLeaf {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ → σ} (hf : Primrec₂ f) {fp : α × List σ → ℕ} (hp : Primrec fp) :
    Primrec fun x : α × List σ ↦ stepLeaf f x (fp x) :=
  Primrec.option_some.comp (hf.comp (Primrec.fst.comp Primrec.id) hp)

/-- Strong-recursion step helper for a unary recursive constructor. -/
@[simp] def stepUnary {α σ : Type*} (f : α → σ → σ) (x : α × List σ) (p : ℕ) : Option σ :=
  (x.2[p]?).map (f x.1)

theorem primrec_stepUnary {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → σ → σ} (hf : Primrec₂ f) {fp : α × List σ → ℕ} (hp : Primrec fp) :
    Primrec fun x : α × List σ ↦ stepUnary f x (fp x) :=
  Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd hp)
    (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

/-- Strong-recursion step helper for an indexed unary recursive constructor. -/
@[simp] def stepIdxUnary {α σ : Type*} (f : α → ℕ × σ → σ) (x : α × List σ) (p : ℕ) : Option σ :=
  (x.2[p.unpair.2]?).map fun v ↦ f x.1 (p.unpair.1, v)

theorem primrec_stepIdxUnary {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → ℕ × σ → σ} (hf : Primrec₂ f) {fp : α × List σ → ℕ} (hp : Primrec fp) :
    Primrec fun x : α × List σ ↦ stepIdxUnary f x (fp x) :=
  Primrec.option_map
    (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hp)))
    (hf.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (hp.comp Primrec.fst))) Primrec.snd))

/-- Strong-recursion step helper for a binary recursive constructor. -/
@[simp] def stepBinary {α σ : Type*} (f : α → σ × σ → σ) (x : α × List σ) (p : ℕ) : Option σ :=
  (x.2[p.unpair.1]?).bind fun v₁ ↦ (x.2[p.unpair.2]?).map fun v₂ ↦ f x.1 (v₁, v₂)

theorem primrec_stepBinary {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → σ × σ → σ} (hf : Primrec₂ f) {fp : α × List σ → ℕ} (hp : Primrec fp) :
    Primrec fun x : α × List σ ↦ stepBinary f x (fp x) :=
  Primrec.option_bind
    (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hp)))
    (Primrec.option_map
      ((Primrec.list_getElem?.comp Primrec.snd
        (Primrec.snd.comp (Primrec.unpair.comp hp))).comp Primrec.fst)
      (hf.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))

theorem primrec₂_of_code_step {α τ σ : Type*} [Primcodable α] [Denumerable τ] [Primcodable σ]
    (F : α → τ → σ) {G : α → List σ → Option σ} (hG : Primrec₂ G)
    (hstep : ∀ (a : α) (n : ℕ),
      G a ((List.range n).map fun k ↦ F a (Denumerable.ofNat τ k)) =
        some (F a (Denumerable.ofNat τ n))) :
    Primrec₂ F := by
  have hrec : Primrec₂ fun (a : α) (n : ℕ) ↦ F a (Denumerable.ofNat τ n) :=
    Primrec.nat_strong_rec (fun a n ↦ F a (Denumerable.ofNat τ n)) hG hstep
  exact (hrec.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨a, t⟩ ↦ by simp

/-- Removes all occurrences of variable index `k` from a free-variable list `l`. -/
def removeVar (k : ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun x acc ↦ if x = k then acc else x :: acc) []

@[simp]
theorem mem_removeVar_iff {k x : ℕ} {l : List ℕ} :
    x ∈ removeVar k l ↔ x ∈ l ∧ x ≠ k := by
  induction l with
  | nil => simp [removeVar]
  | cons a s ih =>
    have hcons : removeVar k (a :: s) = if a = k then removeVar k s else a :: removeVar k s := rfl
    rw [hcons, List.mem_cons]
    split_ifs with hak
    · subst hak
      rw [ih]
      exact ⟨fun ⟨hs, hne⟩ ↦ ⟨Or.inr hs, hne⟩,
        fun ⟨hor, hne⟩ ↦ ⟨hor.resolve_left hne, hne⟩⟩
    · simp only [List.mem_cons, ih]
      exact ⟨fun h ↦ h.elim (fun hxa ↦ ⟨Or.inl hxa, hxa ▸ hak⟩)
        (fun ⟨hs, hxk⟩ ↦ ⟨Or.inr hs, hxk⟩),
        fun ⟨h, hxk⟩ ↦ h.elim Or.inl (fun hs ↦ Or.inr ⟨hs, hxk⟩)⟩

theorem primrec_removeVar : Primrec₂ removeVar :=
  Primrec.list_foldr Primrec.snd (Primrec.const [])
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).to₂

end CodingHelpers

/-! ### 2. Single-Sorted `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)` Syntax (`RealPow2Term`, `RealPow2Formula`) -/

section RealPow2Syntax

/-- Countable single-sorted ring terms over `(ℝ, 0, 1, +, -, ·)`. -/
inductive RealPow2Term : Type
  | var : ℕ → RealPow2Term
  | zero : RealPow2Term
  | one : RealPow2Term
  | add : RealPow2Term → RealPow2Term → RealPow2Term
  | sub : RealPow2Term → RealPow2Term → RealPow2Term
  | mul : RealPow2Term → RealPow2Term → RealPow2Term
  | neg : RealPow2Term → RealPow2Term
  deriving DecidableEq, Repr

/-- Evaluates a `RealPow2Term` under variable assignment `ρ : ℕ → ℝ`. -/
@[simp] noncomputable def RealPow2Term.eval (ρ : ℕ → ℝ) : RealPow2Term → ℝ
  | .var n => ρ n
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval ρ + t₂.eval ρ
  | .sub t₁ t₂ => t₁.eval ρ - t₂.eval ρ
  | .mul t₁ t₂ => t₁.eval ρ * t₂.eval ρ
  | .neg t => -(t.eval ρ)

/-- Free variables of a `RealPow2Term`. -/
def RealPow2Term.freeVars : RealPow2Term → List ℕ
  | .var n => [n]
  | .zero | .one => []
  | .add t₁ t₂ | .sub t₁ t₂ | .mul t₁ t₂ => t₁.freeVars ++ t₂.freeVars
  | .neg t => t.freeVars

theorem RealPow2Term.eval_congr_of_freeVars {t : RealPow2Term} {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ n ∈ t.freeVars, ρ₁ n = ρ₂ n) :
    t.eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | var n => exact h n (List.mem_singleton_self n)
  | zero | one => rfl
  | add _ _ ih₁ ih₂ =>
    simp only [RealPow2Term.freeVars, List.mem_append] at h
    simp [RealPow2Term.eval, ih₁ fun n hn ↦ h n (Or.inl hn), ih₂ fun n hn ↦ h n (Or.inr hn)]
  | sub _ _ ih₁ ih₂ =>
    simp only [RealPow2Term.freeVars, List.mem_append] at h
    simp [RealPow2Term.eval, ih₁ fun n hn ↦ h n (Or.inl hn), ih₂ fun n hn ↦ h n (Or.inr hn)]
  | mul _ _ ih₁ ih₂ =>
    simp only [RealPow2Term.freeVars, List.mem_append] at h
    simp [RealPow2Term.eval, ih₁ fun n hn ↦ h n (Or.inl hn), ih₂ fun n hn ↦ h n (Or.inr hn)]
  | neg _ ih => simp [RealPow2Term.eval, ih h]

/-- Explicit bijection `RealPow2Term → ℕ` via `0 = zero`, `1 = one`, and modulo-5 tag coding. -/
def encodeRealPow2Term : RealPow2Term → ℕ
  | .zero => 0
  | .one => 1
  | .var n => 5 * n + 2
  | .add t₁ t₂ => 5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 3
  | .sub t₁ t₂ => 5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 4
  | .mul t₁ t₂ => 5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 5
  | .neg t => 5 * encodeRealPow2Term t + 6

/-- Inverse decoder `ℕ → RealPow2Term` for `encodeRealPow2Term`. -/
def ofNatRealPow2Term : ℕ → RealPow2Term
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let p := n / 5
    have _hp : p < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
    match n % 5 with
    | 0 => .var p
    | 1 => .add (ofNatRealPow2Term p.unpair.1) (ofNatRealPow2Term p.unpair.2)
    | 2 => .sub (ofNatRealPow2Term p.unpair.1) (ofNatRealPow2Term p.unpair.2)
    | 3 => .mul (ofNatRealPow2Term p.unpair.1) (ofNatRealPow2Term p.unpair.2)
    | _ => .neg (ofNatRealPow2Term p)
termination_by n => n
decreasing_by
  all_goals
    first
      | exact _hp
      | exact (Nat.unpair_left_le _).trans_lt _hp
      | exact (Nat.unpair_right_le _).trans_lt _hp

@[simp]
theorem encodeRealPow2Term_ofNatRealPow2Term (n : ℕ) :
    encodeRealPow2Term (ofNatRealPow2Term n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [ofNatRealPow2Term, encodeRealPow2Term]
    | n + 2 =>
      have hp : n / 5 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
      have h1 : (n / 5).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 5).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hp
      have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rw [ofNatRealPow2Term]
      rcases hmod with hr | hr | hr | hr | hr <;>
        simp only [hr, encodeRealPow2Term, ih _ hp, ih _ h1, ih _ h2, Nat.pair_unpair] <;> omega

@[simp]
theorem ofNatRealPow2Term_encodeRealPow2Term (t : RealPow2Term) :
    ofNatRealPow2Term (encodeRealPow2Term t) = t := by
  induction t with
  | zero | one => simp [encodeRealPow2Term, ofNatRealPow2Term]
  | var k =>
    change ofNatRealPow2Term ((5 * k) + 2) = .var k
    rw [ofNatRealPow2Term]; simp
  | add t₁ t₂ ih₁ ih₂ =>
    change ofNatRealPow2Term
      ((5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 1) + 2) = .add t₁ t₂
    rw [ofNatRealPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ =>
    change ofNatRealPow2Term
      ((5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 2) + 2) = .sub t₁ t₂
    rw [ofNatRealPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    change ofNatRealPow2Term
      ((5 * Nat.pair (encodeRealPow2Term t₁) (encodeRealPow2Term t₂) + 3) + 2) = .mul t₁ t₂
    rw [ofNatRealPow2Term]; simp [mul_add_div_self, ih₁, ih₂]
  | neg t ih =>
    change ofNatRealPow2Term ((5 * encodeRealPow2Term t + 4) + 2) = .neg t
    rw [ofNatRealPow2Term]; simp [mul_add_div_self, ih]

instance instDenumerableRealPow2Term : Denumerable RealPow2Term where
  encode := encodeRealPow2Term
  decode n := some (ofNatRealPow2Term n)
  encodek t := congrArg some (ofNatRealPow2Term_encodeRealPow2Term t)
  decode_inv n := ⟨ofNatRealPow2Term n, rfl, encodeRealPow2Term_ofNatRealPow2Term n⟩

instance instPrimcodableRealPow2Term : Primcodable RealPow2Term :=
  Primcodable.ofDenumerable RealPow2Term

theorem RealPow2Term.primrec_var : Primrec RealPow2Term.var :=
  primrec_encode_leaf 5 2 RealPow2Term.var fun _ ↦ rfl

theorem RealPow2Term.primrec₂_add : Primrec₂ RealPow2Term.add :=
  primrec₂_encode_pair 5 3 RealPow2Term.add fun _ _ ↦ rfl

theorem RealPow2Term.primrec₂_sub : Primrec₂ RealPow2Term.sub :=
  primrec₂_encode_pair 5 4 RealPow2Term.sub fun _ _ ↦ rfl

theorem RealPow2Term.primrec₂_mul : Primrec₂ RealPow2Term.mul :=
  primrec₂_encode_pair 5 5 RealPow2Term.mul fun _ _ ↦ rfl

theorem RealPow2Term.primrec_neg : Primrec RealPow2Term.neg :=
  primrec_encode_leaf 5 6 RealPow2Term.neg fun _ ↦ rfl

/-- Primitive-recursive structural fold on `RealPow2Term`. -/
theorem RealPow2Term.primrec₂_fold {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fvar : α → ℕ → σ} (hvar : Primrec₂ fvar)
    {fzero : α → σ} (hzero : Primrec fzero)
    {fone : α → σ} (hone : Primrec fone)
    {fadd : α → σ × σ → σ} (hadd : Primrec₂ fadd)
    {fsub : α → σ × σ → σ} (hsub : Primrec₂ fsub)
    {fmul : α → σ × σ → σ} (hmul : Primrec₂ fmul)
    {fneg : α → σ → σ} (hneg : Primrec₂ fneg) :
    Primrec₂ (fun (a : α) (t : RealPow2Term) ↦
      RealPow2Term.rec (motive := fun _ ↦ σ) (fvar a) (fzero a) (fone a)
        (fun _ _ r₁ r₂ ↦ fadd a (r₁, r₂))
        (fun _ _ r₁ r₂ ↦ fsub a (r₁, r₂))
        (fun _ _ r₁ r₂ ↦ fmul a (r₁, r₂))
        (fun _ r ↦ fneg a r) t) := by
  let F (a : α) (t : RealPow2Term) : σ :=
    RealPow2Term.rec (motive := fun _ ↦ σ) (fvar a) (fzero a) (fone a)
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
      let p := m / 5
      let r := m % 5
      if r = 0 then stepLeaf fvar (a, L) p
      else if r = 1 then stepBinary fadd (a, L) p
      else if r = 2 then stepBinary fsub (a, L) p
      else if r = 3 then stepBinary fmul (a, L) p
      else stepUnary fneg (a, L) p
  have hn : Primrec fun x : α × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hm : Primrec fun x : α × List σ ↦ x.2.length - 2 := Primrec.nat_sub.comp hn (Primrec.const 2)
  have hp : Primrec fun x : α × List σ ↦ (x.2.length - 2) / 5 :=
    Primrec.nat_div.comp hm (Primrec.const 5)
  have hr : Primrec fun x : α × List σ ↦ (x.2.length - 2) % 5 :=
    Primrec.nat_mod.comp hm (Primrec.const 5)
  have hzOpt : Primrec fun x : α × List σ ↦ some (fzero x.1) :=
    Primrec.option_some.comp (hzero.comp Primrec.fst)
  have hoOpt : Primrec fun x : α × List σ ↦ some (fone x.1) :=
    Primrec.option_some.comp (hone.comp Primrec.fst)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) hzOpt
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) hoOpt
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_stepLeaf hvar hp)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stepBinary hadd hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stepBinary hsub hp)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_stepBinary hmul hp)
                (primrec_stepUnary hneg hp))))))
  refine primrec₂_of_code_step F hG fun a n ↦ ?_
  change G a ((List.range n).map fun k ↦ F a (ofNatRealPow2Term k)) =
    some (F a (ofNatRealPow2Term n))
  match n with
  | 0 => rw [ofNatRealPow2Term]; simp [G, F]
  | 1 => rw [ofNatRealPow2Term]; simp [G, F]
  | n + 2 =>
    have hlt : n / 5 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
    have h1 : (n / 5).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hlt
    have h2 : (n / 5).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hlt
    have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rw [ofNatRealPow2Term]
    rcases hmod with hr_eq | hr_eq | hr_eq | hr_eq | hr_eq <;>
      simp [G, hr_eq, hlt, h1, h2, F]

theorem RealPow2Term.primrec_freeVars : Primrec RealPow2Term.freeVars := by
  have hbin : Primrec₂ fun (_ : Unit) (p : List ℕ × List ℕ) ↦ p.1 ++ p.2 :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have h2 := RealPow2Term.primrec₂_fold (α := Unit)
    (fvar := fun _ n ↦ [n]) (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (fzero := fun _ ↦ []) (Primrec.const [])
    (fone := fun _ ↦ []) (Primrec.const [])
    hbin hbin hbin (fneg := fun _ r ↦ r) Primrec.snd
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun t ↦ ?_
  induction t <;> simp_all [RealPow2Term.freeVars]

/-- Countable single-sorted first-order formulas over `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)`. -/
inductive RealPow2Formula : Type
  | isPow2 : RealPow2Term → RealPow2Formula
  | eq : RealPow2Term → RealPow2Term → RealPow2Formula
  | gt : RealPow2Term → RealPow2Term → RealPow2Formula
  | not : RealPow2Formula → RealPow2Formula
  | and : RealPow2Formula → RealPow2Formula → RealPow2Formula
  | existsReal : ℕ → RealPow2Formula → RealPow2Formula
  deriving DecidableEq, Repr

/-- Tarski satisfaction of `RealPow2Formula` in `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)`. -/
@[simp] noncomputable def RealPow2Formula.eval (ρ : ℕ → ℝ) : RealPow2Formula → Prop
  | .isPow2 t => ∃ z : ℤ, iota z = t.eval ρ
  | .eq t₁ t₂ => t₁.eval ρ = t₂.eval ρ
  | .gt t₁ t₂ => t₂.eval ρ < t₁.eval ρ
  | .not φ => ¬ φ.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .existsReal n φ => ∃ r : ℝ, φ.eval (Function.update ρ n r)

/-- Derived connectives on `RealPow2Formula`. -/
def RealPow2Formula.or (φ ψ : RealPow2Formula) : RealPow2Formula :=
  .not (.and (.not φ) (.not ψ))

/-- Derived non-strict inequality `t₁ ≤ t₂` on `RealPow2Formula`. -/
def RealPow2Formula.le (t₁ t₂ : RealPow2Term) : RealPow2Formula :=
  .not (.gt t₁ t₂)

/-- Derived strict inequality `t₁ < t₂` on `RealPow2Formula`. -/
def RealPow2Formula.lt (t₁ t₂ : RealPow2Term) : RealPow2Formula :=
  .gt t₂ t₁

/-- Natural-number power `t ^ k` in `RealPow2Term`. -/
def RealPow2Term.powNat (t : RealPow2Term) : ℕ → RealPow2Term
  | 0 => .one
  | k + 1 => .mul t (t.powNat k)

@[simp]
theorem RealPow2Formula.eval_or (ρ : ℕ → ℝ) (φ ψ : RealPow2Formula) :
    (φ.or ψ).eval ρ ↔ φ.eval ρ ∨ ψ.eval ρ := by
  simp [RealPow2Formula.or]; tauto

@[simp]
theorem RealPow2Formula.eval_le (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Formula.le t₁ t₂).eval ρ ↔ t₁.eval ρ ≤ t₂.eval ρ := by
  simp [RealPow2Formula.le]

@[simp]
theorem RealPow2Formula.eval_lt (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Formula.lt t₁ t₂).eval ρ ↔ t₁.eval ρ < t₂.eval ρ := by
  simp [RealPow2Formula.lt]

@[simp]
theorem RealPow2Term.eval_powNat (ρ : ℕ → ℝ) (t : RealPow2Term) (k : ℕ) :
    (t.powNat k).eval ρ = (t.eval ρ) ^ k := by
  induction k with
  | zero => simp [RealPow2Term.powNat]
  | succ k ih => simp [RealPow2Term.powNat, ih, pow_succ']

/-- Free variables of a `RealPow2Formula`. -/
def RealPow2Formula.freeVars : RealPow2Formula → List ℕ
  | .isPow2 t => t.freeVars
  | .eq t₁ t₂ | .gt t₁ t₂ => t₁.freeVars ++ t₂.freeVars
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ++ ψ.freeVars
  | .existsReal n φ => removeVar n φ.freeVars

/-- Syntactic check returning `true` iff `ψ` is a closed sentence. -/
def RealPow2Formula.IsClosed (ψ : RealPow2Formula) : Bool :=
  ψ.freeVars.isEmpty

theorem RealPow2Formula.eval_congr_of_freeVars {ψ : RealPow2Formula} {ρ₁ ρ₂ : ℕ → ℝ}
    (h : ∀ n ∈ ψ.freeVars, ρ₁ n = ρ₂ n) :
    ψ.eval ρ₁ ↔ ψ.eval ρ₂ := by
  induction ψ generalizing ρ₁ ρ₂ with
  | isPow2 t => simp [RealPow2Formula.eval, RealPow2Term.eval_congr_of_freeVars h]
  | eq t₁ t₂ =>
    simp only [RealPow2Formula.freeVars, List.mem_append] at h
    simp [RealPow2Formula.eval,
      RealPow2Term.eval_congr_of_freeVars fun n hn ↦ h n (Or.inl hn),
      RealPow2Term.eval_congr_of_freeVars fun n hn ↦ h n (Or.inr hn)]
  | gt t₁ t₂ =>
    simp only [RealPow2Formula.freeVars, List.mem_append] at h
    simp [RealPow2Formula.eval,
      RealPow2Term.eval_congr_of_freeVars fun n hn ↦ h n (Or.inl hn),
      RealPow2Term.eval_congr_of_freeVars fun n hn ↦ h n (Or.inr hn)]
  | not _ ih => exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    simp only [RealPow2Formula.freeVars, List.mem_append] at h
    exact and_congr (ih₁ fun n hn ↦ h n (Or.inl hn)) (ih₂ fun n hn ↦ h n (Or.inr hn))
  | existsReal k _ ih =>
    simp only [RealPow2Formula.freeVars, mem_removeVar_iff] at h
    refine exists_congr fun r ↦ ih fun j hj ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, h j ⟨hj, hjk⟩]

theorem RealPow2Formula.eval_iff_forall_of_isClosed {ψ : RealPow2Formula}
    (hcl : ψ.IsClosed = true) :
    (∀ ρ : ℕ → ℝ, ψ.eval ρ) ↔ ψ.eval (fun _ ↦ 0) := by
  simp only [RealPow2Formula.IsClosed, List.isEmpty_iff] at hcl
  refine ⟨fun h ↦ h _, fun h0 ρ ↦ ?_⟩
  exact (RealPow2Formula.eval_congr_of_freeVars fun n hn ↦ by simp [hcl] at hn).mpr h0

/-- Explicit bijection `RealPow2Formula → ℕ` via modulo-6 tag coding. -/
def encodeRealPow2Formula : RealPow2Formula → ℕ
  | .isPow2 t => 6 * Encodable.encode t
  | .eq t₁ t₂ => 6 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 1
  | .gt t₁ t₂ => 6 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 2
  | .not φ => 6 * encodeRealPow2Formula φ + 3
  | .and φ ψ => 6 * Nat.pair (encodeRealPow2Formula φ) (encodeRealPow2Formula ψ) + 4
  | .existsReal n φ => 6 * Nat.pair n (encodeRealPow2Formula φ) + 5

/-- Inverse decoder `ℕ → RealPow2Formula` for `encodeRealPow2Formula`. -/
def ofNatRealPow2Formula (n : ℕ) : RealPow2Formula :=
  let p := n / 6
  if h0 : n % 6 = 0 then
    .isPow2 (Denumerable.ofNat RealPow2Term p)
  else
    have hp : p < n := div_lt_of_mod_ne_zero (by decide) h0
    match n % 6 with
    | 1 =>
      .eq (Denumerable.ofNat RealPow2Term p.unpair.1)
        (Denumerable.ofNat RealPow2Term p.unpair.2)
    | 2 =>
      .gt (Denumerable.ofNat RealPow2Term p.unpair.1)
        (Denumerable.ofNat RealPow2Term p.unpair.2)
    | 3 => .not (ofNatRealPow2Formula p)
    | 4 => .and (ofNatRealPow2Formula p.unpair.1) (ofNatRealPow2Formula p.unpair.2)
    | _ => .existsReal p.unpair.1 (ofNatRealPow2Formula p.unpair.2)
termination_by n
decreasing_by
  all_goals
    first
      | exact hp
      | exact (Nat.unpair_left_le _).trans_lt hp
      | exact (Nat.unpair_right_le _).trans_lt hp

@[simp]
theorem encodeRealPow2Formula_ofNatRealPow2Formula (n : ℕ) :
    encodeRealPow2Formula (ofNatRealPow2Formula n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n % 6 = 0
    · rw [ofNatRealPow2Formula]
      simp only [h0, ↓reduceDIte, encodeRealPow2Formula, Denumerable.encode_ofNat]
      omega
    · have hp : n / 6 < n := div_lt_of_mod_ne_zero (by decide) h0
      have h1 : (n / 6).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 6).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hp
      rw [ofNatRealPow2Formula]; simp only [h0, ↓reduceDIte]
      have hmod : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
      rcases hmod with hr | hr | hr | hr | hr <;>
        simp only [hr, encodeRealPow2Formula, Denumerable.encode_ofNat, ih _ hp, ih _ h1, ih _ h2,
          Nat.pair_unpair] <;> omega

@[simp]
theorem ofNatRealPow2Formula_encodeRealPow2Formula (ψ : RealPow2Formula) :
    ofNatRealPow2Formula (encodeRealPow2Formula ψ) = ψ := by
  induction ψ with
  | isPow2 t =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]
    simp only [Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 6)]
    exact congrArg RealPow2Formula.isPow2 (ofNatRealPow2Term_encodeRealPow2Term t)
  | eq t₁ t₂ =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]
    simp only [Nat.mul_add_mod, (by decide : 1 % 6 = 1), Nat.one_ne_zero, ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 6) (by decide : 1 < 6), Nat.unpair_pair]
    exact congrArg₂ RealPow2Formula.eq
      (ofNatRealPow2Term_encodeRealPow2Term t₁) (ofNatRealPow2Term_encodeRealPow2Term t₂)
  | gt t₁ t₂ =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]
    simp only [Nat.mul_add_mod, (by decide : 2 % 6 = 2), (by decide : (2 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 6) (by decide : 2 < 6), Nat.unpair_pair]
    exact congrArg₂ RealPow2Formula.gt
      (ofNatRealPow2Term_encodeRealPow2Term t₁) (ofNatRealPow2Term_encodeRealPow2Term t₂)
  | not _ ih =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]; simp [mul_add_div_self, ih]
  | and _ _ ih₁ ih₂ =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]; simp [mul_add_div_self, ih₁, ih₂]
  | existsReal _ _ ih =>
    rw [encodeRealPow2Formula, ofNatRealPow2Formula]; simp [mul_add_div_self, ih]

instance instDenumerableRealPow2Formula : Denumerable RealPow2Formula where
  encode := encodeRealPow2Formula
  decode n := some (ofNatRealPow2Formula n)
  encodek ψ := congrArg some (ofNatRealPow2Formula_encodeRealPow2Formula ψ)
  decode_inv n := ⟨ofNatRealPow2Formula n, rfl, encodeRealPow2Formula_ofNatRealPow2Formula n⟩

instance instPrimcodableRealPow2Formula : Primcodable RealPow2Formula :=
  Primcodable.ofDenumerable RealPow2Formula

theorem RealPow2Formula.primrec_isPow2 : Primrec RealPow2Formula.isPow2 :=
  primrec_encode_leaf 6 0 RealPow2Formula.isPow2 fun t ↦ by
    change 6 * Encodable.encode t = 6 * Encodable.encode t + 0
    omega

theorem RealPow2Formula.primrec₂_eq : Primrec₂ RealPow2Formula.eq :=
  primrec₂_encode_pair 6 1 RealPow2Formula.eq fun _ _ ↦ rfl

theorem RealPow2Formula.primrec₂_gt : Primrec₂ RealPow2Formula.gt :=
  primrec₂_encode_pair 6 2 RealPow2Formula.gt fun _ _ ↦ rfl

theorem RealPow2Formula.primrec_not : Primrec RealPow2Formula.not :=
  primrec_encode_leaf 6 3 RealPow2Formula.not fun _ ↦ rfl

theorem RealPow2Formula.primrec₂_and : Primrec₂ RealPow2Formula.and :=
  primrec₂_encode_pair 6 4 RealPow2Formula.and fun _ _ ↦ rfl

theorem RealPow2Formula.primrec₂_existsReal : Primrec₂ RealPow2Formula.existsReal :=
  primrec₂_encode_pair 6 5 RealPow2Formula.existsReal fun _ _ ↦ rfl

theorem RealPow2Formula.primrec₂_or : Primrec₂ RealPow2Formula.or :=
  RealPow2Formula.primrec_not.comp
    (RealPow2Formula.primrec₂_and.comp
      (RealPow2Formula.primrec_not.comp Primrec.fst)
      (RealPow2Formula.primrec_not.comp Primrec.snd))

theorem RealPow2Formula.primrec₂_le : Primrec₂ RealPow2Formula.le :=
  RealPow2Formula.primrec_not.comp RealPow2Formula.primrec₂_gt

theorem RealPow2Formula.primrec₂_lt : Primrec₂ RealPow2Formula.lt :=
  RealPow2Formula.primrec₂_gt.comp Primrec.snd Primrec.fst

theorem RealPow2Term.primrec₂_powNat : Primrec₂ RealPow2Term.powNat := by
  have hrec : Primrec₂ fun (t : RealPow2Term) (k : ℕ) ↦
      Nat.rec (motive := fun _ ↦ RealPow2Term) RealPow2Term.one
        (fun _ r ↦ RealPow2Term.mul t r) k :=
    Primrec.nat_rec (Primrec.const RealPow2Term.one)
      (RealPow2Term.primrec₂_mul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine hrec.of_eq fun t k ↦ ?_
  induction k with
  | zero => rfl
  | succ _ ih => simp [RealPow2Term.powNat, ← ih]

/-- Primitive-recursive structural fold on `RealPow2Formula`. -/
theorem RealPow2Formula.primrec₂_fold {α σ : Type*} [Primcodable α] [Primcodable σ]
    {fisPow2 : α → RealPow2Term → σ} (hisPow2 : Primrec₂ fisPow2)
    {feq : α → RealPow2Term × RealPow2Term → σ} (heq : Primrec₂ feq)
    {fgt : α → RealPow2Term × RealPow2Term → σ} (hgt : Primrec₂ fgt)
    {fnot : α → σ → σ} (hnot : Primrec₂ fnot)
    {fand : α → σ × σ → σ} (hand : Primrec₂ fand)
    {fex : α → ℕ × σ → σ} (hex : Primrec₂ fex) :
    Primrec₂ (fun (a : α) (ψ : RealPow2Formula) ↦
      RealPow2Formula.rec (motive := fun _ ↦ σ)
        (fun t ↦ fisPow2 a t)
        (fun t₁ t₂ ↦ feq a (t₁, t₂))
        (fun t₁ t₂ ↦ fgt a (t₁, t₂))
        (fun _ r ↦ fnot a r)
        (fun _ _ r₁ r₂ ↦ fand a (r₁, r₂))
        (fun k _ r ↦ fex a (k, r)) ψ) := by
  let F (a : α) (ψ : RealPow2Formula) : σ :=
    RealPow2Formula.rec (motive := fun _ ↦ σ)
      (fun t ↦ fisPow2 a t)
      (fun t₁ t₂ ↦ feq a (t₁, t₂))
      (fun t₁ t₂ ↦ fgt a (t₁, t₂))
      (fun _ r ↦ fnot a r)
      (fun _ _ r₁ r₂ ↦ fand a (r₁, r₂))
      (fun k _ r ↦ fex a (k, r)) ψ
  let decTermPair : ℕ → RealPow2Term × RealPow2Term := fun p ↦
    (Denumerable.ofNat RealPow2Term p.unpair.1, Denumerable.ofNat RealPow2Term p.unpair.2)
  have hdecPair : Primrec decTermPair :=
    Primrec.pair ((Primrec.ofNat RealPow2Term).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.ofNat RealPow2Term).comp (Primrec.snd.comp Primrec.unpair))
  let f0 : α → ℕ → σ := fun a p ↦ fisPow2 a (Denumerable.ofNat RealPow2Term p)
  have hf0 : Primrec₂ f0 := hisPow2.comp Primrec.fst ((Primrec.ofNat RealPow2Term).comp Primrec.snd)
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
    else stepIdxUnary fex (a, L) p
  have hn : Primrec fun x : α × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hp : Primrec fun x : α × List σ ↦ x.2.length / 6 := Primrec.nat_div.comp hn (Primrec.const 6)
  have hr : Primrec fun x : α × List σ ↦ x.2.length % 6 := Primrec.nat_mod.comp hn (Primrec.const 6)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) (primrec_stepLeaf hf0 hp)
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (primrec_stepLeaf hf1 hp)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (primrec_stepLeaf hf2 hp)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3)) (primrec_stepUnary hnot hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4)) (primrec_stepBinary hand hp)
              (primrec_stepIdxUnary hex hp)))))
  refine primrec₂_of_code_step F hG fun a n ↦ ?_
  change G a ((List.range n).map fun k ↦ F a (ofNatRealPow2Formula k)) =
    some (F a (ofNatRealPow2Formula n))
  by_cases h0 : n % 6 = 0
  · rw [ofNatRealPow2Formula]; simp [G, h0, F, f0]
  · have hlt : n / 6 < n := div_lt_of_mod_ne_zero (by decide) h0
    have h1 : (n / 6).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hlt
    have h2 : (n / 6).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hlt
    have hmod : n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rw [ofNatRealPow2Formula]
    rcases hmod with hm | hm | hm | hm | hm <;>
      simp [G, hm, hlt, h1, h2, F, f1, f2, decTermPair]

theorem RealPow2Formula.primrec_freeVars : Primrec RealPow2Formula.freeVars := by
  have htermPair : Primrec₂ fun (_ : Unit) (p : RealPow2Term × RealPow2Term) ↦
      p.1.freeVars ++ p.2.freeVars :=
    Primrec.list_append.comp
      (RealPow2Term.primrec_freeVars.comp (Primrec.fst.comp Primrec.snd))
      (RealPow2Term.primrec_freeVars.comp (Primrec.snd.comp Primrec.snd))
  have h2 := RealPow2Formula.primrec₂_fold (α := Unit)
    (fisPow2 := fun _ t ↦ t.freeVars) (RealPow2Term.primrec_freeVars.comp Primrec.snd)
    htermPair htermPair
    (fnot := fun _ r ↦ r) Primrec.snd
    (fand := fun _ p ↦ p.1 ++ p.2)
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fex := fun _ p ↦ removeVar p.1 p.2)
    (primrec_removeVar.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine (h2.comp (Primrec.const ()) Primrec.id).of_eq fun ψ ↦ ?_
  induction ψ <;> simp_all [RealPow2Formula.freeVars]

theorem RealPow2Formula.primrec_isClosed : Primrec RealPow2Formula.IsClosed := by
  have hempty : Primrec (List.isEmpty : List ℕ → Bool) :=
    (Primrec.eq.decide.comp Primrec.list_length (Primrec.const 0)).of_eq fun l ↦ by
      cases l <;> rfl
  exact hempty.comp RealPow2Formula.primrec_freeVars

theorem RealPow2Term.eval_var (ρ : ℕ → ℝ) (n : ℕ) : (RealPow2Term.var n).eval ρ = ρ n := rfl
theorem RealPow2Term.eval_zero (ρ : ℕ → ℝ) : RealPow2Term.zero.eval ρ = 0 := rfl
theorem RealPow2Term.eval_one (ρ : ℕ → ℝ) : RealPow2Term.one.eval ρ = 1 := rfl
theorem RealPow2Term.eval_add (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Term.add t₁ t₂).eval ρ = t₁.eval ρ + t₂.eval ρ := rfl
theorem RealPow2Term.eval_sub (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Term.sub t₁ t₂).eval ρ = t₁.eval ρ - t₂.eval ρ := rfl
theorem RealPow2Term.eval_mul (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Term.mul t₁ t₂).eval ρ = t₁.eval ρ * t₂.eval ρ := rfl
theorem RealPow2Term.eval_neg (ρ : ℕ → ℝ) (t : RealPow2Term) :
    (RealPow2Term.neg t).eval ρ = -(t.eval ρ) := rfl

theorem RealPow2Formula.eval_isPow2 (ρ : ℕ → ℝ) (t : RealPow2Term) :
    (RealPow2Formula.isPow2 t).eval ρ ↔ ∃ z : ℤ, iota z = t.eval ρ := Iff.rfl
theorem RealPow2Formula.eval_eq (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Formula.eq t₁ t₂).eval ρ ↔ t₁.eval ρ = t₂.eval ρ := Iff.rfl
theorem RealPow2Formula.eval_gt (ρ : ℕ → ℝ) (t₁ t₂ : RealPow2Term) :
    (RealPow2Formula.gt t₁ t₂).eval ρ ↔ t₂.eval ρ < t₁.eval ρ := Iff.rfl
theorem RealPow2Formula.eval_not (ρ : ℕ → ℝ) (φ : RealPow2Formula) :
    (RealPow2Formula.not φ).eval ρ ↔ ¬ φ.eval ρ := Iff.rfl
theorem RealPow2Formula.eval_and (ρ : ℕ → ℝ) (φ ψ : RealPow2Formula) :
    (RealPow2Formula.and φ ψ).eval ρ ↔ φ.eval ρ ∧ ψ.eval ρ := Iff.rfl
theorem RealPow2Formula.eval_existsReal (ρ : ℕ → ℝ) (n : ℕ) (φ : RealPow2Formula) :
    (RealPow2Formula.existsReal n φ).eval ρ ↔ ∃ r : ℝ, φ.eval (Function.update ρ n r) := Iff.rfl

end RealPow2Syntax

end Papers.arxiv_1608_05787
