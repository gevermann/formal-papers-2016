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

public import Papers.arxiv_1608_05787.SpecSyntax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gödel Coding and Decidability of `T_0` (`Theorem 6.2(a)`)

Formalizes **Theorem 6.2(a)** (`t:Eike`, `lmcs_final.tex` lines 2466–2536):

1. Explicit `Denumerable` / `Primcodable` Gödel codings and primitive-recursive structural folds
   for the three-sorted base specification language `L_0` (`SpecKleeneTerm`, mutually inductive
   `SpecIntTerm` / `SpecRealTerm`, and `SpecFormula ExtSig.empty`).
2. Division-free primitive-recursive translation `compileSpec0 : SpecFormula ExtSig.empty →
   RealPow2Formula` embedding the full three-sorted structure `S_0` (Kleene algebra, Presburger
   arithmetic with divisibility predicates `kℤ`, ordered field `ℝ`, `iota : ℤ → ℝ`, and
   `floorLog2Abs : ℝ → ℤ`) into `(ℝ, 0, 1, +, -, ·, >, 2^ℤ)`.
3. Transfer of van den Dries's decidability theorem (`computablePred_realPow2_eval_default`)
   yielding **Theorem 6.2(a)** (`computablePred_specFormula0_sentence_truth`): the first-order
   theory `T_0` of `S_0` is decidable (`ComputablePred`).
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. `Denumerable` / `Primcodable` Coding for `SpecKleeneTerm` -/

section KleeneCoding

/-- Explicit bijection `SpecKleeneTerm → ℕ`. -/
def encodeSpecKleeneTerm : SpecKleeneTerm → ℕ
  | .ff => 0
  | .uu => 1
  | .tt => 2
  | .var k => 4 * k + 3
  | .kneg t => 4 * encodeSpecKleeneTerm t + 4
  | .kland t₁ t₂ => 4 * Nat.pair (encodeSpecKleeneTerm t₁) (encodeSpecKleeneTerm t₂) + 5
  | .klor t₁ t₂ => 4 * Nat.pair (encodeSpecKleeneTerm t₁) (encodeSpecKleeneTerm t₂) + 6

/-- Inverse decoder `ℕ → SpecKleeneTerm`. -/
def ofNatSpecKleeneTerm : ℕ → SpecKleeneTerm
  | 0 => .ff
  | 1 => .uu
  | 2 => .tt
  | n + 3 =>
    let p := n / 4
    have _hp : p < n + 3 := Nat.lt_of_le_of_lt (Nat.div_le_self n 4) (by omega)
    match n % 4 with
    | 0 => .var p
    | 1 => .kneg (ofNatSpecKleeneTerm p)
    | 2 => .kland (ofNatSpecKleeneTerm p.unpair.1) (ofNatSpecKleeneTerm p.unpair.2)
    | _ => .klor (ofNatSpecKleeneTerm p.unpair.1) (ofNatSpecKleeneTerm p.unpair.2)
termination_by n => n
decreasing_by
  all_goals
    first
      | exact _hp
      | exact (Nat.unpair_left_le _).trans_lt _hp
      | exact (Nat.unpair_right_le _).trans_lt _hp

@[simp] theorem encodeSpecKleeneTerm_ofNat (n : ℕ) :
    encodeSpecKleeneTerm (ofNatSpecKleeneTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => simp [ofNatSpecKleeneTerm, encodeSpecKleeneTerm]
    | n + 3 =>
      have hp : n / 4 < n + 3 := Nat.lt_of_le_of_lt (Nat.div_le_self n 4) (by omega)
      have h1 : (n / 4).unpair.1 < n + 3 := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 4).unpair.2 < n + 3 := (Nat.unpair_right_le _).trans_lt hp
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rw [ofNatSpecKleeneTerm]
      rcases hmod with hr | hr | hr | hr <;>
        simp only [hr, encodeSpecKleeneTerm, ih _ hp, ih _ h1, ih _ h2, Nat.pair_unpair] <;> omega

@[simp] theorem ofNatSpecKleeneTerm_encode (t : SpecKleeneTerm) :
    ofNatSpecKleeneTerm (encodeSpecKleeneTerm t) = t := by
  induction t with
  | ff | uu | tt => simp [encodeSpecKleeneTerm, ofNatSpecKleeneTerm]
  | var k => change ofNatSpecKleeneTerm ((4 * k) + 3) = .var k; rw [ofNatSpecKleeneTerm]; simp
  | kneg t ih =>
    change ofNatSpecKleeneTerm ((4 * encodeSpecKleeneTerm t + 1) + 3) = .kneg t
    rw [ofNatSpecKleeneTerm]; simp [mul_add_div_self, ih]
  | kland t₁ t₂ ih₁ ih₂ =>
    change ofNatSpecKleeneTerm
      ((4 * Nat.pair (encodeSpecKleeneTerm t₁) (encodeSpecKleeneTerm t₂) + 2) + 3) = .kland t₁ t₂
    rw [ofNatSpecKleeneTerm]; simp [mul_add_div_self, ih₁, ih₂]
  | klor t₁ t₂ ih₁ ih₂ =>
    change ofNatSpecKleeneTerm
      ((4 * Nat.pair (encodeSpecKleeneTerm t₁) (encodeSpecKleeneTerm t₂) + 3) + 3) = .klor t₁ t₂
    rw [ofNatSpecKleeneTerm]; simp [mul_add_div_self, ih₁, ih₂]

instance instDenumerableSpecKleeneTerm : Denumerable SpecKleeneTerm where
  encode := encodeSpecKleeneTerm
  decode n := some (ofNatSpecKleeneTerm n)
  encodek t := congrArg some (ofNatSpecKleeneTerm_encode t)
  decode_inv n := ⟨ofNatSpecKleeneTerm n, rfl, encodeSpecKleeneTerm_ofNat n⟩

instance instPrimcodableSpecKleeneTerm : Primcodable SpecKleeneTerm :=
  Primcodable.ofDenumerable SpecKleeneTerm

theorem SpecKleeneTerm.primrec_fold {σ : Type*} [Primcodable σ]
    {fvar : ℕ → σ} (hvar : Primrec fvar) (fff fuu ftt : σ)
    {fkneg : σ → σ} (hkneg : Primrec fkneg)
    {fkland : σ × σ → σ} (hkland : Primrec fkland)
    {fklor : σ × σ → σ} (hklor : Primrec fklor) :
    Primrec (fun t : SpecKleeneTerm ↦
      SpecKleeneTerm.rec (motive := fun _ ↦ σ) fvar fff fuu ftt
        (fun _ r ↦ fkneg r) (fun _ _ r₁ r₂ ↦ fkland (r₁, r₂))
        (fun _ _ r₁ r₂ ↦ fklor (r₁, r₂)) t) := by
  let F (t : SpecKleeneTerm) : σ :=
    SpecKleeneTerm.rec (motive := fun _ ↦ σ) fvar fff fuu ftt
      (fun _ r ↦ fkneg r) (fun _ _ r₁ r₂ ↦ fkland (r₁, r₂)) (fun _ _ r₁ r₂ ↦ fklor (r₁, r₂)) t
  let G (_ : Unit) (L : List σ) : Option σ :=
    let n := L.length
    if n = 0 then some fff
    else if n = 1 then some fuu
    else if n = 2 then some ftt
    else
      let m := n - 3; let p := m / 4; let r := m % 4
      if r = 0 then stepLeaf (fun _ k ↦ fvar k) ((), L) p
      else if r = 1 then stepUnary (fun _ x ↦ fkneg x) ((), L) p
      else if r = 2 then stepBinary (fun _ x ↦ fkland x) ((), L) p
      else stepBinary (fun _ x ↦ fklor x) ((), L) p
  have hn : Primrec fun x : Unit × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hm : Primrec fun x : Unit × List σ ↦ x.2.length - 3 :=
    Primrec.nat_sub.comp hn (Primrec.const 3)
  have hp : Primrec fun x : Unit × List σ ↦ (x.2.length - 3) / 4 :=
    Primrec.nat_div.comp hm (Primrec.const 4)
  have hr : Primrec fun x : Unit × List σ ↦ (x.2.length - 3) % 4 :=
    Primrec.nat_mod.comp hm (Primrec.const 4)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some fff))
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const (some fuu))
        (Primrec.ite (Primrec.eq.comp hn (Primrec.const 2)) (Primrec.const (some ftt))
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
            (primrec_stepLeaf (hvar.comp Primrec.snd).to₂ hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
              (primrec_stepUnary (hkneg.comp Primrec.snd).to₂ hp)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
                (primrec_stepBinary (hkland.comp Primrec.snd).to₂ hp)
                (primrec_stepBinary (hklor.comp Primrec.snd).to₂ hp))))))
  have h2 := primrec₂_of_code_step (fun (_ : Unit) (t : SpecKleeneTerm) ↦ F t) hG fun _ n ↦ by
    change G () ((List.range n).map fun k ↦ F (ofNatSpecKleeneTerm k)) =
      some (F (ofNatSpecKleeneTerm n))
    match n with
    | 0 => rw [ofNatSpecKleeneTerm]; simp [G, F]
    | 1 => rw [ofNatSpecKleeneTerm]; simp [G, F]
    | 2 => rw [ofNatSpecKleeneTerm]; simp [G, F]
    | n + 3 =>
      have hlt : n / 4 < n + 3 := Nat.lt_of_le_of_lt (Nat.div_le_self n 4) (by omega)
      have h1 : (n / 4).unpair.1 < n + 3 := (Nat.unpair_left_le _).trans_lt hlt
      have h2 : (n / 4).unpair.2 < n + 3 := (Nat.unpair_right_le _).trans_lt hlt
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rw [ofNatSpecKleeneTerm]
      rcases hmod with hr_eq | hr_eq | hr_eq | hr_eq <;> simp [G, hr_eq, hlt, h1, h2, F]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem SpecKleeneTerm.primrec_freeVars : Primrec SpecKleeneTerm.freeVars := by
  have hbin : Primrec fun p : List ℕ × List ℕ ↦ p.1 ++ p.2 :=
    Primrec.list_append.comp Primrec.fst Primrec.snd
  refine (SpecKleeneTerm.primrec_fold (Primrec.list_cons.comp Primrec.id (Primrec.const []))
    [] [] [] Primrec.id hbin hbin).of_eq fun t ↦ ?_
  induction t <;> simp_all [SpecKleeneTerm.freeVars_var, SpecKleeneTerm.freeVars_ff,
    SpecKleeneTerm.freeVars_uu, SpecKleeneTerm.freeVars_tt, SpecKleeneTerm.freeVars_kneg,
    SpecKleeneTerm.freeVars_kland, SpecKleeneTerm.freeVars_klor]

end KleeneCoding

/-! ### 2. Mutual `Denumerable` / `Primcodable` Coding for `SpecIntTerm` and `SpecRealTerm` -/

section MutualTermCoding

mutual
/-- Explicit bijection `SpecIntTerm → ℕ`. -/
def encodeSpecIntTerm : SpecIntTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var k => 5 * k + 2
  | .add t₁ t₂ => 5 * Nat.pair (encodeSpecIntTerm t₁) (encodeSpecIntTerm t₂) + 3
  | .sub t₁ t₂ => 5 * Nat.pair (encodeSpecIntTerm t₁) (encodeSpecIntTerm t₂) + 4
  | .neg t => 5 * encodeSpecIntTerm t + 5
  | .floorLog2Abs r => 5 * encodeSpecRealTerm r + 6

/-- Explicit bijection `SpecRealTerm → ℕ`. -/
def encodeSpecRealTerm : SpecRealTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var k => 6 * k + 2
  | .add r₁ r₂ => 6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 3
  | .sub r₁ r₂ => 6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 4
  | .mul r₁ r₂ => 6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 5
  | .neg r => 6 * encodeSpecRealTerm r + 6
  | .iota t => 6 * encodeSpecIntTerm t + 7
end

mutual
/-- Inverse decoder `ℕ → SpecIntTerm`. -/
def ofNatSpecIntTerm : ℕ → SpecIntTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let p := n / 5
    have _hp : p < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
    match n % 5 with
    | 0 => .var p
    | 1 => .add (ofNatSpecIntTerm p.unpair.1) (ofNatSpecIntTerm p.unpair.2)
    | 2 => .sub (ofNatSpecIntTerm p.unpair.1) (ofNatSpecIntTerm p.unpair.2)
    | 3 => .neg (ofNatSpecIntTerm p)
    | _ => .floorLog2Abs (ofNatSpecRealTerm p)
termination_by n => n
decreasing_by
  all_goals
    first
      | exact _hp
      | exact (Nat.unpair_left_le _).trans_lt _hp
      | exact (Nat.unpair_right_le _).trans_lt _hp

/-- Inverse decoder `ℕ → SpecRealTerm`. -/
def ofNatSpecRealTerm : ℕ → SpecRealTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let p := n / 6
    have _hp : p < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
    match n % 6 with
    | 0 => .var p
    | 1 => .add (ofNatSpecRealTerm p.unpair.1) (ofNatSpecRealTerm p.unpair.2)
    | 2 => .sub (ofNatSpecRealTerm p.unpair.1) (ofNatSpecRealTerm p.unpair.2)
    | 3 => .mul (ofNatSpecRealTerm p.unpair.1) (ofNatSpecRealTerm p.unpair.2)
    | 4 => .neg (ofNatSpecRealTerm p)
    | _ => .iota (ofNatSpecIntTerm p)
termination_by n => n
decreasing_by
  all_goals
    first
      | exact _hp
      | exact (Nat.unpair_left_le _).trans_lt _hp
      | exact (Nat.unpair_right_le _).trans_lt _hp
end

private theorem encode_ofNat_mutual (n : ℕ) :
    encodeSpecIntTerm (ofNatSpecIntTerm n) = n ∧ encodeSpecRealTerm (ofNatSpecRealTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [ofNatSpecIntTerm, ofNatSpecRealTerm, encodeSpecIntTerm, encodeSpecRealTerm]
    | n + 2 =>
      constructor
      · have hp : n / 5 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
        have h1 : (n / 5).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hp
        have h2 : (n / 5).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hp
        have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rw [ofNatSpecIntTerm]
        rcases hmod with hr | hr | hr | hr | hr <;>
          simp only [hr, encodeSpecIntTerm, (ih _ hp).1, (ih _ hp).2, (ih _ h1).1, (ih _ h2).1,
            Nat.pair_unpair] <;> omega
      · have hp : n / 6 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
        have h1 : (n / 6).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hp
        have h2 : (n / 6).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hp
        have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
          omega
        rw [ofNatSpecRealTerm]
        rcases hmod with hr | hr | hr | hr | hr | hr <;>
          simp only [hr, encodeSpecRealTerm, (ih _ hp).1, (ih _ hp).2, (ih _ h1).2, (ih _ h2).2,
            Nat.pair_unpair] <;> omega

@[simp] theorem encodeSpecIntTerm_ofNat (n : ℕ) :
    encodeSpecIntTerm (ofNatSpecIntTerm n) = n := (encode_ofNat_mutual n).1

@[simp] theorem encodeSpecRealTerm_ofNat (n : ℕ) :
    encodeSpecRealTerm (ofNatSpecRealTerm n) = n := (encode_ofNat_mutual n).2

mutual
private theorem ofNat_encode_int : ∀ t : SpecIntTerm, ofNatSpecIntTerm (encodeSpecIntTerm t) = t
  | .zero => by simp [encodeSpecIntTerm, ofNatSpecIntTerm]
  | .one => by simp [encodeSpecIntTerm, ofNatSpecIntTerm]
  | .var k => by change ofNatSpecIntTerm ((5 * k) + 2) = .var k; rw [ofNatSpecIntTerm]; simp
  | .add t₁ t₂ => by
    change ofNatSpecIntTerm ((5 * Nat.pair (encodeSpecIntTerm t₁) (encodeSpecIntTerm t₂) + 1) + 2)
      = .add t₁ t₂
    rw [ofNatSpecIntTerm]; simp [mul_add_div_self, ofNat_encode_int t₁, ofNat_encode_int t₂]
  | .sub t₁ t₂ => by
    change ofNatSpecIntTerm ((5 * Nat.pair (encodeSpecIntTerm t₁) (encodeSpecIntTerm t₂) + 2) + 2)
      = .sub t₁ t₂
    rw [ofNatSpecIntTerm]; simp [mul_add_div_self, ofNat_encode_int t₁, ofNat_encode_int t₂]
  | .neg t => by
    change ofNatSpecIntTerm ((5 * encodeSpecIntTerm t + 3) + 2) = .neg t
    rw [ofNatSpecIntTerm]; simp [mul_add_div_self, ofNat_encode_int t]
  | .floorLog2Abs r => by
    change ofNatSpecIntTerm ((5 * encodeSpecRealTerm r + 4) + 2) = .floorLog2Abs r
    rw [ofNatSpecIntTerm]; simp [mul_add_div_self, ofNat_encode_real r]

private theorem ofNat_encode_real :
    ∀ r : SpecRealTerm, ofNatSpecRealTerm (encodeSpecRealTerm r) = r
  | .zero => by simp [encodeSpecRealTerm, ofNatSpecRealTerm]
  | .one => by simp [encodeSpecRealTerm, ofNatSpecRealTerm]
  | .var k => by change ofNatSpecRealTerm ((6 * k) + 2) = .var k; rw [ofNatSpecRealTerm]; simp
  | .add r₁ r₂ => by
    change ofNatSpecRealTerm ((6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 1)
      + 2) = .add r₁ r₂
    rw [ofNatSpecRealTerm]; simp [mul_add_div_self, ofNat_encode_real r₁, ofNat_encode_real r₂]
  | .sub r₁ r₂ => by
    change ofNatSpecRealTerm ((6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 2)
      + 2) = .sub r₁ r₂
    rw [ofNatSpecRealTerm]; simp [mul_add_div_self, ofNat_encode_real r₁, ofNat_encode_real r₂]
  | .mul r₁ r₂ => by
    change ofNatSpecRealTerm ((6 * Nat.pair (encodeSpecRealTerm r₁) (encodeSpecRealTerm r₂) + 3)
      + 2) = .mul r₁ r₂
    rw [ofNatSpecRealTerm]; simp [mul_add_div_self, ofNat_encode_real r₁, ofNat_encode_real r₂]
  | .neg r => by
    change ofNatSpecRealTerm ((6 * encodeSpecRealTerm r + 4) + 2) = .neg r
    rw [ofNatSpecRealTerm]; simp [mul_add_div_self, ofNat_encode_real r]
  | .iota t => by
    change ofNatSpecRealTerm ((6 * encodeSpecIntTerm t + 5) + 2) = .iota t
    rw [ofNatSpecRealTerm]; simp [mul_add_div_self, ofNat_encode_int t]
end

theorem ofNat_encode_mutual :
    (∀ t : SpecIntTerm, ofNatSpecIntTerm (encodeSpecIntTerm t) = t) ∧
    (∀ r : SpecRealTerm, ofNatSpecRealTerm (encodeSpecRealTerm r) = r) :=
  ⟨ofNat_encode_int, ofNat_encode_real⟩

instance instDenumerableSpecIntTerm : Denumerable SpecIntTerm where
  encode := encodeSpecIntTerm
  decode n := some (ofNatSpecIntTerm n)
  encodek t := congrArg some (ofNat_encode_mutual.1 t)
  decode_inv n := ⟨ofNatSpecIntTerm n, rfl, encodeSpecIntTerm_ofNat n⟩

instance instPrimcodableSpecIntTerm : Primcodable SpecIntTerm :=
  Primcodable.ofDenumerable SpecIntTerm

instance instDenumerableSpecRealTerm : Denumerable SpecRealTerm where
  encode := encodeSpecRealTerm
  decode n := some (ofNatSpecRealTerm n)
  encodek r := congrArg some (ofNat_encode_mutual.2 r)
  decode_inv n := ⟨ofNatSpecRealTerm n, rfl, encodeSpecRealTerm_ofNat n⟩

instance instPrimcodableSpecRealTerm : Primcodable SpecRealTerm :=
  Primcodable.ofDenumerable SpecRealTerm

/-- Joint primitive-recursive structural recursion principle for mutually inductive
`SpecIntTerm` and `SpecRealTerm` via strong course-of-values recursion on `σ × σ`. -/
theorem specIntReal_primrec_mutual {σ : Type*} [Primcodable σ]
    (FI : SpecIntTerm → σ) (FR : SpecRealTerm → σ)
    {fiVar : ℕ → σ} (hiVar : Primrec fiVar) (fiZero fiOne : σ)
    {fiAdd : σ × σ → σ} (hiAdd : Primrec fiAdd)
    {fiSub : σ × σ → σ} (hiSub : Primrec fiSub)
    {fiNeg : σ → σ} (hiNeg : Primrec fiNeg)
    {fiLog : σ → σ} (hiLog : Primrec fiLog)
    {frVar : ℕ → σ} (hrVar : Primrec frVar) (frZero frOne : σ)
    {frAdd : σ × σ → σ} (hrAdd : Primrec frAdd)
    {frSub : σ × σ → σ} (hrSub : Primrec frSub)
    {frMul : σ × σ → σ} (hrMul : Primrec frMul)
    {frNeg : σ → σ} (hrNeg : Primrec frNeg)
    {frIota : σ → σ} (hrIota : Primrec frIota)
    (hI0 : FI .zero = fiZero) (hI1 : FI .one = fiOne)
    (hIv : ∀ k, FI (.var k) = fiVar k)
    (hIa : ∀ t₁ t₂, FI (.add t₁ t₂) = fiAdd (FI t₁, FI t₂))
    (hIs : ∀ t₁ t₂, FI (.sub t₁ t₂) = fiSub (FI t₁, FI t₂))
    (hIn : ∀ t, FI (.neg t) = fiNeg (FI t))
    (hIl : ∀ r, FI (.floorLog2Abs r) = fiLog (FR r))
    (hR0 : FR .zero = frZero) (hR1 : FR .one = frOne)
    (hRv : ∀ k, FR (.var k) = frVar k)
    (hRa : ∀ r₁ r₂, FR (.add r₁ r₂) = frAdd (FR r₁, FR r₂))
    (hRs : ∀ r₁ r₂, FR (.sub r₁ r₂) = frSub (FR r₁, FR r₂))
    (hRm : ∀ r₁ r₂, FR (.mul r₁ r₂) = frMul (FR r₁, FR r₂))
    (hRn : ∀ r, FR (.neg r) = frNeg (FR r))
    (hRi : ∀ t, FR (.iota t) = frIota (FI t)) :
    Primrec FI ∧ Primrec FR := by
  let stepI (L : List (σ × σ)) : Option σ :=
    let n := L.length
    if n = 0 then some fiZero
    else if n = 1 then some fiOne
    else
      let m := n - 2; let p := m / 5; let r := m % 5
      if r = 0 then some (fiVar p)
      else if r = 1 then (L[p.unpair.1]?).bind fun a ↦ (L[p.unpair.2]?).map fun b ↦ fiAdd (a.1, b.1)
      else if r = 2 then (L[p.unpair.1]?).bind fun a ↦ (L[p.unpair.2]?).map fun b ↦ fiSub (a.1, b.1)
      else if r = 3 then (L[p]?).map fun a ↦ fiNeg a.1
      else (L[p]?).map fun a ↦ fiLog a.2
  let stepR (L : List (σ × σ)) : Option σ :=
    let n := L.length
    if n = 0 then some frZero
    else if n = 1 then some frOne
    else
      let m := n - 2; let p := m / 6; let r := m % 6
      if r = 0 then some (frVar p)
      else if r = 1 then (L[p.unpair.1]?).bind fun a ↦ (L[p.unpair.2]?).map fun b ↦ frAdd (a.2, b.2)
      else if r = 2 then (L[p.unpair.1]?).bind fun a ↦ (L[p.unpair.2]?).map fun b ↦ frSub (a.2, b.2)
      else if r = 3 then (L[p.unpair.1]?).bind fun a ↦ (L[p.unpair.2]?).map fun b ↦ frMul (a.2, b.2)
      else if r = 4 then (L[p]?).map fun a ↦ frNeg a.2
      else (L[p]?).map fun a ↦ frIota a.1
  let G (_ : Unit) (L : List (σ × σ)) : Option (σ × σ) :=
    (stepI L).bind fun a ↦ (stepR L).map fun b ↦ (a, b)
  have hn : Primrec fun L : List (σ × σ) ↦ L.length := Primrec.list_length
  have hm : Primrec fun L : List (σ × σ) ↦ L.length - 2 := Primrec.nat_sub.comp hn (Primrec.const 2)
  have hp5 : Primrec fun L : List (σ × σ) ↦ (L.length - 2) / 5 :=
    Primrec.nat_div.comp hm (Primrec.const 5)
  have hr5 : Primrec fun L : List (σ × σ) ↦ (L.length - 2) % 5 :=
    Primrec.nat_mod.comp hm (Primrec.const 5)
  have hp6 : Primrec fun L : List (σ × σ) ↦ (L.length - 2) / 6 :=
    Primrec.nat_div.comp hm (Primrec.const 6)
  have hr6 : Primrec fun L : List (σ × σ) ↦ (L.length - 2) % 6 :=
    Primrec.nat_mod.comp hm (Primrec.const 6)
  have hstepI : Primrec stepI :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some fiZero))
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const (some fiOne))
        (Primrec.ite (Primrec.eq.comp hr5 (Primrec.const 0))
          (Primrec.option_some.comp (hiVar.comp hp5))
          (Primrec.ite (Primrec.eq.comp hr5 (Primrec.const 1))
            (Primrec.option_bind
              (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hp5)))
              (Primrec.option_map
                (Primrec.list_getElem?.comp Primrec.fst
                  (Primrec.snd.comp (Primrec.unpair.comp (hp5.comp Primrec.fst))))
                (hiAdd.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
                  (Primrec.fst.comp Primrec.snd)))))
            (Primrec.ite (Primrec.eq.comp hr5 (Primrec.const 2))
              (Primrec.option_bind
                (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hp5)))
                (Primrec.option_map
                  (Primrec.list_getElem?.comp Primrec.fst
                    (Primrec.snd.comp (Primrec.unpair.comp (hp5.comp Primrec.fst))))
                  (hiSub.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
                    (Primrec.fst.comp Primrec.snd)))))
              (Primrec.ite (Primrec.eq.comp hr5 (Primrec.const 3))
                (Primrec.option_map (Primrec.list_getElem?.comp Primrec.id hp5)
                  (hiNeg.comp (Primrec.fst.comp Primrec.snd)))
                (Primrec.option_map (Primrec.list_getElem?.comp Primrec.id hp5)
                  (hiLog.comp (Primrec.snd.comp Primrec.snd))))))))
  have hstepR : Primrec stepR :=
    Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some frZero))
      (Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const (some frOne))
        (Primrec.ite (Primrec.eq.comp hr6 (Primrec.const 0))
          (Primrec.option_some.comp (hrVar.comp hp6))
          (Primrec.ite (Primrec.eq.comp hr6 (Primrec.const 1))
            (Primrec.option_bind
              (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hp6)))
              (Primrec.option_map
                (Primrec.list_getElem?.comp Primrec.fst
                  (Primrec.snd.comp (Primrec.unpair.comp (hp6.comp Primrec.fst))))
                (hrAdd.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
                  (Primrec.snd.comp Primrec.snd)))))
            (Primrec.ite (Primrec.eq.comp hr6 (Primrec.const 2))
              (Primrec.option_bind
                (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hp6)))
                (Primrec.option_map
                  (Primrec.list_getElem?.comp Primrec.fst
                    (Primrec.snd.comp (Primrec.unpair.comp (hp6.comp Primrec.fst))))
                  (hrSub.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
                    (Primrec.snd.comp Primrec.snd)))))
              (Primrec.ite (Primrec.eq.comp hr6 (Primrec.const 3))
                (Primrec.option_bind
                  (Primrec.list_getElem?.comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp
                    hp6)))
                  (Primrec.option_map
                    (Primrec.list_getElem?.comp Primrec.fst
                      (Primrec.snd.comp (Primrec.unpair.comp (hp6.comp Primrec.fst))))
                    (hrMul.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
                      (Primrec.snd.comp Primrec.snd)))))
                (Primrec.ite (Primrec.eq.comp hr6 (Primrec.const 4))
                  (Primrec.option_map (Primrec.list_getElem?.comp Primrec.id hp6)
                    (hrNeg.comp (Primrec.snd.comp Primrec.snd)))
                  (Primrec.option_map (Primrec.list_getElem?.comp Primrec.id hp6)
                    (hrIota.comp (Primrec.fst.comp Primrec.snd)))))))))
  have hG : Primrec₂ G :=
    (Primrec.option_bind (hstepI.comp Primrec.snd)
      (Primrec.option_map (hstepR.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  have hrec : Primrec₂ fun (_ : Unit) (n : ℕ) ↦
      (FI (ofNatSpecIntTerm n), FR (ofNatSpecRealTerm n)) := by
    refine Primrec.nat_strong_rec (fun _ n ↦ (FI (ofNatSpecIntTerm n), FR (ofNatSpecRealTerm n)))
      hG fun _ n ↦ ?_
    have hsi : stepI ((List.range n).map fun k ↦ (FI (ofNatSpecIntTerm k),
      FR (ofNatSpecRealTerm k))) =
        some (FI (ofNatSpecIntTerm n)) := by
      match n with
      | 0 => rw [ofNatSpecIntTerm]; simp [stepI, hI0]
      | 1 => rw [ofNatSpecIntTerm]; simp [stepI, hI1]
      | n + 2 =>
        have hlt : n / 5 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 5) (by omega)
        have h1 : (n / 5).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hlt
        have h2 : (n / 5).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hlt
        have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rw [ofNatSpecIntTerm]
        rcases hmod with hr | hr | hr | hr | hr <;>
          simp [stepI, hr, hlt, h1, h2, hIv, hIa, hIs, hIn, hIl]
    have hsr : stepR ((List.range n).map fun k ↦ (FI (ofNatSpecIntTerm k),
      FR (ofNatSpecRealTerm k))) =
        some (FR (ofNatSpecRealTerm n)) := by
      match n with
      | 0 => rw [ofNatSpecRealTerm]; simp [stepR, hR0]
      | 1 => rw [ofNatSpecRealTerm]; simp [stepR, hR1]
      | n + 2 =>
        have hlt : n / 6 < n + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self n 6) (by omega)
        have h1 : (n / 6).unpair.1 < n + 2 := (Nat.unpair_left_le _).trans_lt hlt
        have h2 : (n / 6).unpair.2 < n + 2 := (Nat.unpair_right_le _).trans_lt hlt
        have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
          omega
        rw [ofNatSpecRealTerm]
        rcases hmod with hr | hr | hr | hr | hr | hr <;>
          simp [stepR, hr, hlt, h1, h2, hRv, hRa, hRs, hRm, hRn, hRi]
    simp [G, hsi, hsr]
  have hnat : Primrec fun n : ℕ ↦ (FI (ofNatSpecIntTerm n), FR (ofNatSpecRealTerm n)) :=
    hrec.comp (Primrec.const ()) Primrec.id
  refine ⟨((Primrec.fst.comp hnat).comp Primrec.encode).of_eq fun t ↦ ?_,
    ((Primrec.snd.comp hnat).comp Primrec.encode).of_eq fun r ↦ ?_⟩
  · exact congrArg FI (ofNat_encode_mutual.1 t)
  · exact congrArg FR (ofNat_encode_mutual.2 r)

theorem specIntReal_primrec_freeVars :
    Primrec SpecIntTerm.freeVars ∧ Primrec SpecRealTerm.freeVars := by
  have hmerge : Primrec fun p : (List ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      (p.1.1 ++ p.2.1, p.1.2 ++ p.2.2) :=
    Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact specIntReal_primrec_mutual SpecIntTerm.freeVars SpecRealTerm.freeVars
    (Primrec.pair (Primrec.list_cons.comp Primrec.id (Primrec.const [])) (Primrec.const []))
    ([], []) ([], []) hmerge hmerge Primrec.id Primrec.id
    (Primrec.pair (Primrec.const []) (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
    ([], []) ([], []) hmerge hmerge hmerge Primrec.id Primrec.id
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦
      rfl)

end MutualTermCoding

/-! ### 3. `Denumerable` / `Primcodable` Coding for `SpecFormula ExtSig.empty` (`L_0`) -/

section SpecFormula0Coding

/-- Explicit bijection `SpecFormula ExtSig.empty → ℕ` via modulo-11 tag coding. -/
def encodeSpecFormula0 : SpecFormula ExtSig.empty → ℕ
  | .kleeneEq t₁ t₂ => 11 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂)
  | .intEq t₁ t₂ => 11 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 1
  | .intLe t₁ t₂ => 11 * Nat.pair (Encodable.encode t₁) (Encodable.encode t₂) + 2
  | .divMult k t => 11 * Nat.pair k (Encodable.encode t) + 3
  | .realEq r₁ r₂ => 11 * Nat.pair (Encodable.encode r₁) (Encodable.encode r₂) + 4
  | .realLt r₁ r₂ => 11 * Nat.pair (Encodable.encode r₁) (Encodable.encode r₂) + 5
  | .not φ => 11 * encodeSpecFormula0 φ + 6
  | .and φ ψ => 11 * Nat.pair (encodeSpecFormula0 φ) (encodeSpecFormula0 ψ) + 7
  | .existsKleene k φ => 11 * Nat.pair k (encodeSpecFormula0 φ) + 8
  | .existsInt k φ => 11 * Nat.pair k (encodeSpecFormula0 φ) + 9
  | .existsReal k φ => 11 * Nat.pair k (encodeSpecFormula0 φ) + 10
  | .graphF f _ _ => Fin.elim0 f
  | .graphG g _ _ => Fin.elim0 g

/-- Inverse decoder `ℕ → SpecFormula ExtSig.empty`. -/
def ofNatSpecFormula0 (n : ℕ) : SpecFormula ExtSig.empty :=
  let p := n / 11
  if h0 : n % 11 = 0 then
    .kleeneEq (Denumerable.ofNat SpecKleeneTerm p.unpair.1)
      (Denumerable.ofNat SpecKleeneTerm p.unpair.2)
  else
    have hp : p < n := div_lt_of_mod_ne_zero (by decide) h0
    match n % 11 with
    | 1 => .intEq (Denumerable.ofNat SpecIntTerm p.unpair.1)
        (Denumerable.ofNat SpecIntTerm p.unpair.2)
    | 2 => .intLe (Denumerable.ofNat SpecIntTerm p.unpair.1)
        (Denumerable.ofNat SpecIntTerm p.unpair.2)
    | 3 => .divMult p.unpair.1 (Denumerable.ofNat SpecIntTerm p.unpair.2)
    | 4 => .realEq (Denumerable.ofNat SpecRealTerm p.unpair.1)
        (Denumerable.ofNat SpecRealTerm p.unpair.2)
    | 5 => .realLt (Denumerable.ofNat SpecRealTerm p.unpair.1)
        (Denumerable.ofNat SpecRealTerm p.unpair.2)
    | 6 => .not (ofNatSpecFormula0 p)
    | 7 => .and (ofNatSpecFormula0 p.unpair.1) (ofNatSpecFormula0 p.unpair.2)
    | 8 => .existsKleene p.unpair.1 (ofNatSpecFormula0 p.unpair.2)
    | 9 => .existsInt p.unpair.1 (ofNatSpecFormula0 p.unpair.2)
    | _ => .existsReal p.unpair.1 (ofNatSpecFormula0 p.unpair.2)
termination_by n
decreasing_by
  all_goals
    first
      | exact hp
      | exact (Nat.unpair_left_le _).trans_lt hp
      | exact (Nat.unpair_right_le _).trans_lt hp

@[simp] theorem encodeSpecFormula0_ofNat (n : ℕ) :
    encodeSpecFormula0 (ofNatSpecFormula0 n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n % 11 = 0
    · rw [ofNatSpecFormula0]
      simp only [h0, ↓reduceDIte, encodeSpecFormula0, Denumerable.encode_ofNat, Nat.pair_unpair]
      omega
    · have hp : n / 11 < n := div_lt_of_mod_ne_zero (by decide) h0
      have h1 : (n / 11).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hp
      have h2 : (n / 11).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hp
      rw [ofNatSpecFormula0]; simp only [h0, ↓reduceDIte]
      have hmod : n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨
          n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
      rcases hmod with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
        simp only [hr, encodeSpecFormula0, Denumerable.encode_ofNat, ih _ hp, ih _ h1, ih _ h2,
          Nat.pair_unpair] <;> omega

@[simp] theorem ofNatSpecFormula0_encode (φ : SpecFormula ExtSig.empty) :
    ofNatSpecFormula0 (encodeSpecFormula0 φ) = φ := by
  induction φ with
  | kleeneEq t₁ t₂ =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_right _ (by decide : 0 < 11),
      Nat.unpair_pair]
    exact congrArg₂ SpecFormula.kleeneEq (ofNatSpecKleeneTerm_encode t₁)
      (ofNatSpecKleeneTerm_encode t₂)
  | intEq t₁ t₂ =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_add_mod, (by decide : 1 % 11 = 1), Nat.one_ne_zero, ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 11) (by decide : 1 < 11), Nat.unpair_pair]
    exact congrArg₂ SpecFormula.intEq (ofNat_encode_mutual.1 t₁) (ofNat_encode_mutual.1 t₂)
  | intLe t₁ t₂ =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_add_mod, (by decide : 2 % 11 = 2), (by decide : (2 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 11) (by decide : 2 < 11), Nat.unpair_pair]
    exact congrArg₂ SpecFormula.intLe (ofNat_encode_mutual.1 t₁) (ofNat_encode_mutual.1 t₂)
  | divMult k t =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_add_mod, (by decide : 3 % 11 = 3), (by decide : (3 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 11) (by decide : 3 < 11), Nat.unpair_pair]
    exact congrArg (SpecFormula.divMult k) (ofNat_encode_mutual.1 t)
  | realEq r₁ r₂ =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_add_mod, (by decide : 4 % 11 = 4), (by decide : (4 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 11) (by decide : 4 < 11), Nat.unpair_pair]
    exact congrArg₂ SpecFormula.realEq (ofNat_encode_mutual.2 r₁) (ofNat_encode_mutual.2 r₂)
  | realLt r₁ r₂ =>
    rw [encodeSpecFormula0, ofNatSpecFormula0]
    simp only [Nat.mul_add_mod, (by decide : 5 % 11 = 5), (by decide : (5 : ℕ) ≠ 0), ↓reduceDIte,
      mul_add_div_self (by decide : 0 < 11) (by decide : 5 < 11), Nat.unpair_pair]
    exact congrArg₂ SpecFormula.realLt (ofNat_encode_mutual.2 r₁) (ofNat_encode_mutual.2 r₂)
  | not _ ih => rw [encodeSpecFormula0, ofNatSpecFormula0]; simp [mul_add_div_self, ih]
  | and _ _ ih₁ ih₂ => rw [encodeSpecFormula0, ofNatSpecFormula0]; simp [mul_add_div_self, ih₁, ih₂]
  | existsKleene _ _ ih => rw [encodeSpecFormula0, ofNatSpecFormula0]; simp [mul_add_div_self, ih]
  | existsInt _ _ ih => rw [encodeSpecFormula0, ofNatSpecFormula0]; simp [mul_add_div_self, ih]
  | existsReal _ _ ih => rw [encodeSpecFormula0, ofNatSpecFormula0]; simp [mul_add_div_self, ih]
  | graphF f _ _ => exact Fin.elim0 f
  | graphG g _ _ => exact Fin.elim0 g

instance instDenumerableSpecFormula0 : Denumerable (SpecFormula ExtSig.empty) where
  encode := encodeSpecFormula0
  decode n := some (ofNatSpecFormula0 n)
  encodek φ := congrArg some (ofNatSpecFormula0_encode φ)
  decode_inv n := ⟨ofNatSpecFormula0 n, rfl, encodeSpecFormula0_ofNat n⟩

instance instPrimcodableSpecFormula0 : Primcodable (SpecFormula ExtSig.empty) :=
  Primcodable.ofDenumerable (SpecFormula ExtSig.empty)

theorem SpecFormula0.primrec_fold {σ : Type*} [Primcodable σ]
    (F : SpecFormula ExtSig.empty → σ)
    {fkEq : SpecKleeneTerm × SpecKleeneTerm → σ} (hkEq : Primrec fkEq)
    {fiEq : SpecIntTerm × SpecIntTerm → σ} (hiEq : Primrec fiEq)
    {fiLe : SpecIntTerm × SpecIntTerm → σ} (hiLe : Primrec fiLe)
    {fdiv : ℕ × SpecIntTerm → σ} (hdiv : Primrec fdiv)
    {frEq : SpecRealTerm × SpecRealTerm → σ} (hrEq : Primrec frEq)
    {frLt : SpecRealTerm × SpecRealTerm → σ} (hrLt : Primrec frLt)
    {fnot : σ → σ} (hnot : Primrec fnot)
    {fand : σ × σ → σ} (hand : Primrec fand)
    {fexK : ℕ × σ → σ} (hexK : Primrec fexK)
    {fexI : ℕ × σ → σ} (hexI : Primrec fexI)
    {fexR : ℕ × σ → σ} (hexR : Primrec fexR)
    (h0 : ∀ t₁ t₂, F (.kleeneEq t₁ t₂) = fkEq (t₁, t₂))
    (h1 : ∀ t₁ t₂, F (.intEq t₁ t₂) = fiEq (t₁, t₂))
    (h2 : ∀ t₁ t₂, F (.intLe t₁ t₂) = fiLe (t₁, t₂))
    (h3 : ∀ k t, F (.divMult k t) = fdiv (k, t))
    (h4 : ∀ r₁ r₂, F (.realEq r₁ r₂) = frEq (r₁, r₂))
    (h5 : ∀ r₁ r₂, F (.realLt r₁ r₂) = frLt (r₁, r₂))
    (h6 : ∀ φ, F (.not φ) = fnot (F φ))
    (h7 : ∀ φ ψ, F (.and φ ψ) = fand (F φ, F ψ))
    (h8 : ∀ k φ, F (.existsKleene k φ) = fexK (k, F φ))
    (h9 : ∀ k φ, F (.existsInt k φ) = fexI (k, F φ))
    (h10 : ∀ k φ, F (.existsReal k φ) = fexR (k, F φ)) :
    Primrec F := by
  let decK : ℕ → SpecKleeneTerm × SpecKleeneTerm :=
    fun p ↦ (Denumerable.ofNat SpecKleeneTerm p.unpair.1,
      Denumerable.ofNat SpecKleeneTerm p.unpair.2)
  let decI : ℕ → SpecIntTerm × SpecIntTerm :=
    fun p ↦ (Denumerable.ofNat SpecIntTerm p.unpair.1, Denumerable.ofNat SpecIntTerm p.unpair.2)
  let decD : ℕ → ℕ × SpecIntTerm := fun p ↦ (p.unpair.1, Denumerable.ofNat SpecIntTerm p.unpair.2)
  let decR : ℕ → SpecRealTerm × SpecRealTerm :=
    fun p ↦ (Denumerable.ofNat SpecRealTerm p.unpair.1, Denumerable.ofNat SpecRealTerm p.unpair.2)
  have hdecK : Primrec decK :=
    Primrec.pair ((Primrec.ofNat SpecKleeneTerm).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.ofNat SpecKleeneTerm).comp (Primrec.snd.comp Primrec.unpair))
  have hdecI : Primrec decI :=
    Primrec.pair ((Primrec.ofNat SpecIntTerm).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.ofNat SpecIntTerm).comp (Primrec.snd.comp Primrec.unpair))
  have hdecD : Primrec decD :=
    Primrec.pair (Primrec.fst.comp Primrec.unpair)
      ((Primrec.ofNat SpecIntTerm).comp (Primrec.snd.comp Primrec.unpair))
  have hdecR : Primrec decR :=
    Primrec.pair ((Primrec.ofNat SpecRealTerm).comp (Primrec.fst.comp Primrec.unpair))
      ((Primrec.ofNat SpecRealTerm).comp (Primrec.snd.comp Primrec.unpair))
  let G (_ : Unit) (L : List σ) : Option σ :=
    let n := L.length; let p := n / 11; let r := n % 11
    if r = 0 then stepLeaf (fun _ q ↦ fkEq (decK q)) ((), L) p
    else if r = 1 then stepLeaf (fun _ q ↦ fiEq (decI q)) ((), L) p
    else if r = 2 then stepLeaf (fun _ q ↦ fiLe (decI q)) ((), L) p
    else if r = 3 then stepLeaf (fun _ q ↦ fdiv (decD q)) ((), L) p
    else if r = 4 then stepLeaf (fun _ q ↦ frEq (decR q)) ((), L) p
    else if r = 5 then stepLeaf (fun _ q ↦ frLt (decR q)) ((), L) p
    else if r = 6 then stepUnary (fun _ x ↦ fnot x) ((), L) p
    else if r = 7 then stepBinary (fun _ x ↦ fand x) ((), L) p
    else if r = 8 then stepIdxUnary (fun _ x ↦ fexK x) ((), L) p
    else if r = 9 then stepIdxUnary (fun _ x ↦ fexI x) ((), L) p
    else stepIdxUnary (fun _ x ↦ fexR x) ((), L) p
  have hn : Primrec fun x : Unit × List σ ↦ x.2.length := Primrec.list_length.comp Primrec.snd
  have hp : Primrec fun x : Unit × List σ ↦ x.2.length / 11 :=
    Primrec.nat_div.comp hn (Primrec.const 11)
  have hr : Primrec fun x : Unit × List σ ↦ x.2.length % 11 :=
    Primrec.nat_mod.comp hn (Primrec.const 11)
  have hG : Primrec₂ G :=
    Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (primrec_stepLeaf ((hkEq.comp hdecK).comp Primrec.snd).to₂ hp)
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
        (primrec_stepLeaf ((hiEq.comp hdecI).comp Primrec.snd).to₂ hp)
        (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2))
          (primrec_stepLeaf ((hiLe.comp hdecI).comp Primrec.snd).to₂ hp)
          (Primrec.ite (Primrec.eq.comp hr (Primrec.const 3))
            (primrec_stepLeaf ((hdiv.comp hdecD).comp Primrec.snd).to₂ hp)
            (Primrec.ite (Primrec.eq.comp hr (Primrec.const 4))
              (primrec_stepLeaf ((hrEq.comp hdecR).comp Primrec.snd).to₂ hp)
              (Primrec.ite (Primrec.eq.comp hr (Primrec.const 5))
                (primrec_stepLeaf ((hrLt.comp hdecR).comp Primrec.snd).to₂ hp)
                (Primrec.ite (Primrec.eq.comp hr (Primrec.const 6))
                  (primrec_stepUnary (hnot.comp Primrec.snd).to₂ hp)
                  (Primrec.ite (Primrec.eq.comp hr (Primrec.const 7))
                    (primrec_stepBinary (hand.comp Primrec.snd).to₂ hp)
                    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 8))
                      (primrec_stepIdxUnary (hexK.comp Primrec.snd).to₂ hp)
                      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 9))
                        (primrec_stepIdxUnary (hexI.comp Primrec.snd).to₂ hp)
                        (primrec_stepIdxUnary (hexR.comp Primrec.snd).to₂ hp))))))))))
  have h2 :=
    primrec₂_of_code_step (fun (_ : Unit) (φ : SpecFormula ExtSig.empty) ↦ F φ) hG fun _ n ↦ by
    change G () ((List.range n).map fun k ↦ F (ofNatSpecFormula0 k)) =
      some (F (ofNatSpecFormula0 n))
    by_cases hm0 : n % 11 = 0
    · rw [ofNatSpecFormula0]; simp [G, hm0, h0, decK]
    · have hlt : n / 11 < n := div_lt_of_mod_ne_zero (by decide) hm0
      have ha : (n / 11).unpair.1 < n := (Nat.unpair_left_le _).trans_lt hlt
      have hb : (n / 11).unpair.2 < n := (Nat.unpair_right_le _).trans_lt hlt
      have hmod : n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨
          n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
      rw [ofNatSpecFormula0]
      rcases hmod with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        simp [G, hm, hlt, ha, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, decI, decD, decR]
  exact h2.comp (Primrec.const ()) Primrec.id

theorem SpecFormula0.primrec_isClosed :
    Primrec (SpecFormula.IsClosed (sig := ExtSig.empty)) := by
  let T := List ℕ × List ℕ × List ℕ
  have hfvK : Primrec fun p : SpecKleeneTerm × SpecKleeneTerm ↦
      (([] : List ℕ), ([] : List ℕ), p.1.freeVars ++ p.2.freeVars) :=
    Primrec.pair (Primrec.const []) (Primrec.pair (Primrec.const [])
      (Primrec.list_append.comp (SpecKleeneTerm.primrec_freeVars.comp Primrec.fst)
        (SpecKleeneTerm.primrec_freeVars.comp Primrec.snd)))
  have hfvI : Primrec fun p : SpecIntTerm × SpecIntTerm ↦
      (p.1.freeVars.1 ++ p.2.freeVars.1, p.1.freeVars.2 ++ p.2.freeVars.2, ([] : List ℕ)) :=
    Primrec.pair
      (Primrec.list_append.comp
        (Primrec.fst.comp (specIntReal_primrec_freeVars.1.comp Primrec.fst))
        (Primrec.fst.comp (specIntReal_primrec_freeVars.1.comp Primrec.snd)))
      (Primrec.pair
        (Primrec.list_append.comp
          (Primrec.snd.comp (specIntReal_primrec_freeVars.1.comp Primrec.fst))
          (Primrec.snd.comp (specIntReal_primrec_freeVars.1.comp Primrec.snd)))
        (Primrec.const []))
  have hfvD : Primrec fun p : ℕ × SpecIntTerm ↦
      (p.2.freeVars.1, p.2.freeVars.2, ([] : List ℕ)) :=
    Primrec.pair (Primrec.fst.comp (specIntReal_primrec_freeVars.1.comp Primrec.snd))
      (Primrec.pair (Primrec.snd.comp (specIntReal_primrec_freeVars.1.comp Primrec.snd))
        (Primrec.const []))
  have hfvR : Primrec fun p : SpecRealTerm × SpecRealTerm ↦
      (p.1.freeVars.1 ++ p.2.freeVars.1, p.1.freeVars.2 ++ p.2.freeVars.2, ([] : List ℕ)) :=
    Primrec.pair
      (Primrec.list_append.comp
        (Primrec.fst.comp (specIntReal_primrec_freeVars.2.comp Primrec.fst))
        (Primrec.fst.comp (specIntReal_primrec_freeVars.2.comp Primrec.snd)))
      (Primrec.pair
        (Primrec.list_append.comp
          (Primrec.snd.comp (specIntReal_primrec_freeVars.2.comp Primrec.fst))
          (Primrec.snd.comp (specIntReal_primrec_freeVars.2.comp Primrec.snd)))
        (Primrec.const []))
  have hand : Primrec fun p : T × T ↦
      (p.1.1 ++ p.2.1, p.1.2.1 ++ p.2.2.1, p.1.2.2 ++ p.2.2.2) :=
    Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.pair
        (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hexK : Primrec fun p : ℕ × T ↦ (p.2.1, p.2.2.1, removeVar p.1 p.2.2.2) :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_removeVar.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hexI : Primrec fun p : ℕ × T ↦ (removeVar p.1 p.2.1, p.2.2.1, p.2.2.2) :=
    Primrec.pair (primrec_removeVar.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have hexR : Primrec fun p : ℕ × T ↦ (p.2.1, removeVar p.1 p.2.2.1, p.2.2.2) :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair
        (primrec_removeVar.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hfv : Primrec (SpecFormula.freeVars (sig := ExtSig.empty)) :=
    SpecFormula0.primrec_fold SpecFormula.freeVars hfvK hfvI hfvI hfvD hfvR hfvR Primrec.id
      hand hexK hexI hexR (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hempty : Primrec (List.isEmpty : List ℕ → Bool) :=
    (Primrec.eq.decide.comp Primrec.list_length (Primrec.const 0)).of_eq fun l ↦ by
      cases l <;> rfl
  exact Primrec.and.comp
    (Primrec.and.comp (hempty.comp (Primrec.fst.comp hfv))
      (hempty.comp (Primrec.fst.comp (Primrec.snd.comp hfv))))
    (hempty.comp (Primrec.snd.comp (Primrec.snd.comp hfv)))

end SpecFormula0Coding


end Papers.arxiv_1608_05787
