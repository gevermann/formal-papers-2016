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

public import Papers.arxiv_1608_05787.SpecTermTrans
import Papers.arxiv_1608_05787.SemanticsHelpers

/-!
# Hoare-Logic Substitution, Slot Renaming, and Frame Preservation

Supporting infrastructure for `HoareLogic.lean`:

- Capture-avoiding slot renaming (`SpecFormula.renameSlots`, `SpecFormula.renameVal`) and state
  update/extension agreement (`envAgreesWithState_setVar`, `envAgreesWithState_extend`).
- Relational Plotkin-powerdomain lifting (`PlotkinRel`) and context-weakening / ghost-frame
  preservation (`evalCmd_rel_of_ctxSub`) for the `while`-loop rule of Figure 3.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Variable Bounds, Capture-Free Slot Renaming, and Context Updates -/

section Substitution

/-- Strict upper bound on all Kleene variable indices in `t`. -/
def SpecKleeneTerm.allVarBound : SpecKleeneTerm → ℕ
  | .ff | .uu | .tt => 0
  | .var k => k + 1
  | .kneg t => t.allVarBound
  | .kland a b | .klor a b => max a.allVarBound b.allVarBound

mutual
/-- Strict upper bound on all integer and real variable indices in `t`. -/
def SpecIntTerm.allVarBound : SpecIntTerm → ℕ
  | .zero | .one => 0
  | .var k => k + 1
  | .add a b | .sub a b => max a.allVarBound b.allVarBound
  | .neg a => a.allVarBound
  | .floorLog2Abs r => r.allVarBound

/-- Strict upper bound on all integer and real variable indices in `r`. -/
def SpecRealTerm.allVarBound : SpecRealTerm → ℕ
  | .zero | .one => 0
  | .var k => k + 1
  | .iota t => t.allVarBound
  | .add a b | .sub a b | .mul a b => max a.allVarBound b.allVarBound
  | .neg a => a.allVarBound
end

/-- Strict upper bound on all variable indices in a `SpecInputTerm`. -/
def SpecInputTerm.allVarBound : {τ : InputTy} → SpecInputTerm τ → ℕ
  | .int, t => SpecIntTerm.allVarBound t
  | .real, r => SpecRealTerm.allVarBound r
  | .realArr n, ts =>
      (List.finRange n.val).foldr (fun i acc ↦ max (SpecRealTerm.allVarBound (ts i)) acc) 0

/-- Strict upper bound on all variable indices in a `SpecInputArgs`. -/
def SpecInputArgs.allVarBound : {tys : List InputTy} → SpecInputArgs tys → ℕ
  | [], _ => 0
  | _ :: _, (t, rest) => max (SpecInputTerm.allVarBound t) (SpecInputArgs.allVarBound rest)

/-- Strict upper bound on all (free or bound) integer, real, and Kleene variable indices in `φ`. -/
def SpecFormula.allVarBound {sig : ExtSig} : SpecFormula sig → ℕ
  | .kleeneEq a b => max a.allVarBound b.allVarBound
  | .intEq a b | .intLe a b => max a.allVarBound b.allVarBound
  | .divMult _ t => t.allVarBound
  | .realEq a b | .realLt a b => max a.allVarBound b.allVarBound
  | .graphF _ args out => max (SpecInputArgs.allVarBound args) out.allVarBound
  | .graphG _ args out => max (SpecInputArgs.allVarBound args) out.allVarBound
  | .not φ => φ.allVarBound
  | .and φ ψ => max φ.allVarBound ψ.allVarBound
  | .existsKleene k φ | .existsInt k φ | .existsReal k φ => max (k + 1) φ.allVarBound

/-- Predicate asserting all free variables of a `SpecRealTerm` belong to context `Γ`. -/
def SpecRealTerm.VarsInCtx (Γ : Ctx) (r : SpecRealTerm) : Prop :=
  (∀ k ∈ r.freeVars.1, Γ.lookup k = some .int) ∧
  (∀ k ∈ r.freeVars.2,
    (∃ x : Var, Γ.lookup x = some .real ∧ k = arrSlot x 0) ∨
    (∃ (x : Var) (n : ℕ+) (i : Fin n.val), Γ.lookup x = some (.realArr n) ∧ k = arrSlot x i.val))

theorem SpecRealTerm.eval_congr_envAgrees {Γ : Ctx} {r : SpecRealTerm} (hr : r.VarsInCtx Γ)
    {σ : State Γ} {ρ₁ ρ₂ : SpecEnv}
    (h1 : EnvAgreesWithState σ ρ₁) (h2 : EnvAgreesWithState σ ρ₂) :
    r.eval ρ₁ = r.eval ρ₂ := by
  refine SpecRealTerm.eval_congr_of_freeVars ?_ ?_
  · intro k hk; have hx := hr.1 k hk; rw [h1.1 hx, h2.1 hx]
  · intro k hk
    rcases hr.2 k hk with ⟨x, hx, rfl⟩ | ⟨x, n, i, hx, rfl⟩
    · rw [h1.2.2.1 hx, h2.2.2.1 hx]
    · rw [h1.2.2.2 hx i, h2.2.2.2 hx i]

/-- Renames Kleene variables in a `SpecKleeneTerm`. -/
def SpecKleeneTerm.renameSlots (fK : ℕ → ℕ) : SpecKleeneTerm → SpecKleeneTerm
  | .ff => .ff
  | .uu => .uu
  | .tt => .tt
  | .var k => .var (fK k)
  | .kneg t => .kneg (t.renameSlots fK)
  | .kland a b => .kland (a.renameSlots fK) (b.renameSlots fK)
  | .klor a b => .klor (a.renameSlots fK) (b.renameSlots fK)

mutual
/-- Renames integer and real variables in a `SpecIntTerm`. -/
def SpecIntTerm.renameSlots (fI fR : ℕ → ℕ) : SpecIntTerm → SpecIntTerm
  | .zero => .zero
  | .one => .one
  | .var k => .var (fI k)
  | .add a b => .add (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .sub a b => .sub (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .neg a => .neg (a.renameSlots fI fR)
  | .floorLog2Abs r => .floorLog2Abs (r.renameSlots fI fR)

/-- Renames integer and real variables in a `SpecRealTerm`. -/
def SpecRealTerm.renameSlots (fI fR : ℕ → ℕ) : SpecRealTerm → SpecRealTerm
  | .zero => .zero
  | .one => .one
  | .var k => .var (fR k)
  | .iota t => .iota (t.renameSlots fI fR)
  | .add a b => .add (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .sub a b => .sub (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .mul a b => .mul (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .neg a => .neg (a.renameSlots fI fR)
end

/-- Renames variables in a `SpecInputTerm`. -/
def SpecInputTerm.renameSlots (fI fR : ℕ → ℕ) : {τ : InputTy} → SpecInputTerm τ → SpecInputTerm τ
  | .int, t => SpecIntTerm.renameSlots fI fR t
  | .real, r => SpecRealTerm.renameSlots fI fR r
  | .realArr _, ts => fun i ↦ SpecRealTerm.renameSlots fI fR (ts i)

/-- Renames variables in a `SpecInputArgs`. -/
def SpecInputArgs.renameSlots (fI fR : ℕ → ℕ) :
    {tys : List InputTy} → SpecInputArgs tys → SpecInputArgs tys
  | [], _ => ()
  | _ :: _, (t, rest) => (SpecInputTerm.renameSlots fI fR t, SpecInputArgs.renameSlots fI fR rest)

/-- Capture-avoiding simultaneous slot renaming on `SpecFormula sig`. -/
def SpecFormula.renameSlots {sig : ExtSig} (fI fR fK : ℕ → ℕ) :
    SpecFormula sig → SpecFormula sig
  | .kleeneEq a b => .kleeneEq (a.renameSlots fK) (b.renameSlots fK)
  | .intEq a b => .intEq (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .intLe a b => .intLe (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .divMult m t => .divMult m (t.renameSlots fI fR)
  | .realEq a b => .realEq (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .realLt a b => .realLt (a.renameSlots fI fR) (b.renameSlots fI fR)
  | .graphF idx args out => .graphF idx (SpecInputArgs.renameSlots fI fR args)
      (out.renameSlots fI fR)
  | .graphG idx args out => .graphG idx (SpecInputArgs.renameSlots fI fR args)
      (out.renameSlots fI fR)
  | .not φ => .not (φ.renameSlots fI fR fK)
  | .and φ ψ => .and (φ.renameSlots fI fR fK) (ψ.renameSlots fI fR fK)
  | .existsKleene j φ => .existsKleene j (φ.renameSlots fI fR (Function.update fK j j))
  | .existsInt j φ => .existsInt j (φ.renameSlots (Function.update fI j j) fR fK)
  | .existsReal j φ => .existsReal j (φ.renameSlots fI (Function.update fR j j) fK)

private lemma eval_kleene_renameSlots (fK : ℕ → ℕ) (t : SpecKleeneTerm) {B : ℕ}
    (hB : t.allVarBound ≤ B) {ρ₁ ρ₂ : SpecEnv}
    (hK : ∀ k < B, ρ₁.kleeneVar (fK k) = ρ₂.kleeneVar k) :
    (t.renameSlots fK).eval ρ₁ = t.eval ρ₂ := by
  induction t with
  | ff | uu | tt => rfl
  | var k => exact hK k (by simp only [SpecKleeneTerm.allVarBound] at hB; omega)
  | kneg a ih => simp [SpecKleeneTerm.renameSlots, ih hB]
  | kland a b iha ihb =>
    simp only [SpecKleeneTerm.allVarBound, max_le_iff] at hB
    simp [SpecKleeneTerm.renameSlots, iha hB.1, ihb hB.2]
  | klor a b iha ihb =>
    simp only [SpecKleeneTerm.allVarBound, max_le_iff] at hB
    simp [SpecKleeneTerm.renameSlots, iha hB.1, ihb hB.2]

mutual
private theorem eval_int_renameSlots (fI fR : ℕ → ℕ) (t : SpecIntTerm) {B : ℕ}
    (hB : t.allVarBound ≤ B) {ρ₁ ρ₂ : SpecEnv}
    (hI : ∀ k < B, ρ₁.intVar (fI k) = ρ₂.intVar k)
    (hR : ∀ k < B, ρ₁.realVar (fR k) = ρ₂.realVar k) :
    (t.renameSlots fI fR).eval ρ₁ = t.eval ρ₂ := by
  match t with
  | .zero | .one => rfl
  | .var k => exact hI k (by simp only [SpecIntTerm.allVarBound] at hB; omega)
  | .add a b =>
    simp only [SpecIntTerm.allVarBound, max_le_iff] at hB
    simp [SpecIntTerm.renameSlots, eval_int_renameSlots fI fR a hB.1 hI hR,
      eval_int_renameSlots fI fR b hB.2 hI hR]
  | .sub a b =>
    simp only [SpecIntTerm.allVarBound, max_le_iff] at hB
    simp [SpecIntTerm.renameSlots, eval_int_renameSlots fI fR a hB.1 hI hR,
      eval_int_renameSlots fI fR b hB.2 hI hR]
  | .neg a =>
    simp [SpecIntTerm.renameSlots, eval_int_renameSlots fI fR a hB hI hR]
  | .floorLog2Abs r =>
    simp [SpecIntTerm.renameSlots, eval_real_renameSlots fI fR r hB hI hR]

private theorem eval_real_renameSlots (fI fR : ℕ → ℕ) (r : SpecRealTerm) {B : ℕ}
    (hB : r.allVarBound ≤ B) {ρ₁ ρ₂ : SpecEnv}
    (hI : ∀ k < B, ρ₁.intVar (fI k) = ρ₂.intVar k)
    (hR : ∀ k < B, ρ₁.realVar (fR k) = ρ₂.realVar k) :
    (r.renameSlots fI fR).eval ρ₁ = r.eval ρ₂ := by
  match r with
  | .zero | .one => rfl
  | .var k => exact hR k (by simp only [SpecRealTerm.allVarBound] at hB; omega)
  | .iota t =>
    simp [SpecRealTerm.renameSlots, eval_int_renameSlots fI fR t hB hI hR]
  | .add a b =>
    simp only [SpecRealTerm.allVarBound, max_le_iff] at hB
    simp [SpecRealTerm.renameSlots, eval_real_renameSlots fI fR a hB.1 hI hR,
      eval_real_renameSlots fI fR b hB.2 hI hR]
  | .sub a b =>
    simp only [SpecRealTerm.allVarBound, max_le_iff] at hB
    simp [SpecRealTerm.renameSlots, eval_real_renameSlots fI fR a hB.1 hI hR,
      eval_real_renameSlots fI fR b hB.2 hI hR]
  | .mul a b =>
    simp only [SpecRealTerm.allVarBound, max_le_iff] at hB
    simp [SpecRealTerm.renameSlots, eval_real_renameSlots fI fR a hB.1 hI hR,
      eval_real_renameSlots fI fR b hB.2 hI hR]
  | .neg a =>
    simp [SpecRealTerm.renameSlots, eval_real_renameSlots fI fR a hB hI hR]
end

private lemma eval_inputArgs_renameSlots (fI fR : ℕ → ℕ) {tys : List InputTy}
    (args : SpecInputArgs tys) {B : ℕ} (hB : SpecInputArgs.allVarBound args ≤ B)
    {ρ₁ ρ₂ : SpecEnv}
    (hI : ∀ k < B, ρ₁.intVar (fI k) = ρ₂.intVar k)
    (hR : ∀ k < B, ρ₁.realVar (fR k) = ρ₂.realVar k) :
    SpecInputArgs.eval ρ₁ (SpecInputArgs.renameSlots fI fR args) = SpecInputArgs.eval ρ₂ args := by
  induction tys with
  | nil => rfl
  | cons τ rest ih =>
    rcases args with ⟨a, as⟩
    simp only [SpecInputArgs.allVarBound, max_le_iff] at hB
    simp only [SpecInputArgs.renameSlots, SpecInputArgs.eval_cons,
      Prod.mk.injEq]
    refine ⟨?_, ih as hB.2⟩
    cases τ with
    | int =>
      exact eval_int_renameSlots fI fR a (by simpa [SpecInputTerm.allVarBound] using hB.1) hI hR
    | real =>
      exact eval_real_renameSlots fI fR a (by simpa [SpecInputTerm.allVarBound] using hB.1) hI hR
    | realArr n =>
      funext i
      have hi : SpecRealTerm.allVarBound (a i) ≤ B := by
        have hmem : ∀ (l : List (Fin n.val)) (j : Fin n.val), j ∈ l →
            SpecRealTerm.allVarBound (a j) ≤
              l.foldr (fun x acc ↦ max (SpecRealTerm.allVarBound (a x)) acc) 0 := by
          intro l; induction l with
          | nil => intro _ h; cases h
          | cons hd tl ihl =>
            intro j hj; rcases List.mem_cons.mp hj with rfl | htl
            · exact le_max_left _ _
            · exact le_trans (ihl j htl) (le_max_right _ _)
        exact le_trans (hmem (List.finRange n.val) i (List.mem_finRange i))
          (by simpa [SpecInputTerm.allVarBound] using hB.1)
      exact eval_real_renameSlots fI fR (a i) hi hI hR

private lemma eval_renameSlots {sig : ExtSig} (I : ExtInterp sig) (φ : SpecFormula sig) {B : ℕ}
    (hB : φ.allVarBound ≤ B) :
    ∀ (fI fR fK : ℕ → ℕ) (ρ₁ ρ₂ : SpecEnv),
      (∀ k < B, fI k = k ∨ B ≤ fI k) →
      (∀ k < B, fR k = k ∨ B ≤ fR k) →
      (∀ k < B, fK k = k ∨ B ≤ fK k) →
      (∀ k < B, ρ₁.intVar (fI k) = ρ₂.intVar k) →
      (∀ k < B, ρ₁.realVar (fR k) = ρ₂.realVar k) →
      (∀ k < B, ρ₁.kleeneVar (fK k) = ρ₂.kleeneVar k) →
      ((φ.renameSlots fI fR fK).eval I ρ₁ ↔ φ.eval I ρ₂) := by
  induction φ with
  | kleeneEq a b =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ _ _ hK
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_kleene_renameSlots fK a hB.1 hK,
      eval_kleene_renameSlots fK b hB.2 hK]
  | intEq a b =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_int_renameSlots fI fR a hB.1 hI hR,
      eval_int_renameSlots fI fR b hB.2 hI hR]
  | intLe a b =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_int_renameSlots fI fR a hB.1 hI hR,
      eval_int_renameSlots fI fR b hB.2 hI hR]
  | divMult m t =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp [SpecFormula.renameSlots, eval_int_renameSlots fI fR t hB hI hR]
  | realEq a b =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_real_renameSlots fI fR a hB.1 hI hR,
      eval_real_renameSlots fI fR b hB.2 hI hR]
  | realLt a b =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_real_renameSlots fI fR a hB.1 hI hR,
      eval_real_renameSlots fI fR b hB.2 hI hR]
  | graphF idx args out =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_inputArgs_renameSlots fI fR args hB.1 hI hR,
      eval_real_renameSlots fI fR out hB.2 hI hR]
  | graphG idx args out =>
    intro fI fR fK ρ₁ ρ₂ _ _ _ hI hR _
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp [SpecFormula.renameSlots, eval_inputArgs_renameSlots fI fR args hB.1 hI hR,
      eval_int_renameSlots fI fR out hB.2 hI hR]
  | not ψ ih =>
    intro fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK
    exact not_congr (ih hB fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    exact and_congr (ih₁ hB.1 fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK)
      (ih₂ hB.2 fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK)
  | existsKleene j ψ ih =>
    intro fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp only [SpecFormula.renameSlots, SpecFormula.eval_existsKleene]
    refine exists_congr fun b ↦ ih hB.2 fI fR (Function.update fK j j)
      (ρ₁.setKleene j b) (ρ₂.setKleene j b) hsI hsR ?_ hI hR ?_
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]; exact hsK k hk
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp [SpecEnv.setKleene_kleeneVar]
      · rw [Function.update_of_ne hkj]
        have hne : fK k ≠ j := by rcases hsK k hk with h | h <;> omega
        simp [SpecEnv.setKleene_kleeneVar, Function.update_of_ne hne,
          Function.update_of_ne hkj, hK k hk]
  | existsInt j ψ ih =>
    intro fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp only [SpecFormula.renameSlots, SpecFormula.eval_existsInt]
    refine exists_congr fun z ↦ ih hB.2 (Function.update fI j j) fR fK
      (ρ₁.setInt j z) (ρ₂.setInt j z) ?_ hsR hsK ?_ hR hK
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]; exact hsI k hk
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp [SpecEnv.setInt_intVar]
      · rw [Function.update_of_ne hkj]
        have hne : fI k ≠ j := by rcases hsI k hk with h | h <;> omega
        simp [SpecEnv.setInt_intVar, Function.update_of_ne hne,
          Function.update_of_ne hkj, hI k hk]
  | existsReal j ψ ih =>
    intro fI fR fK ρ₁ ρ₂ hsI hsR hsK hI hR hK
    simp only [SpecFormula.allVarBound, max_le_iff] at hB
    simp only [SpecFormula.renameSlots, SpecFormula.eval_existsReal]
    refine exists_congr fun r ↦ ih hB.2 fI (Function.update fR j j) fK
      (ρ₁.setReal j r) (ρ₂.setReal j r) hsI ?_ hsK hI ?_ hK
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp
      · rw [Function.update_of_ne hkj]; exact hsR k hk
    · intro k hk; by_cases hkj : k = j
      · subst hkj; simp [SpecEnv.setReal_realVar]
      · rw [Function.update_of_ne hkj]
        have hne : fR k ≠ j := by rcases hsR k hk with h | h <;> omega
        simp [SpecEnv.setReal_realVar, Function.update_of_ne hne,
          Function.update_of_ne hkj, hR k hk]

/-- Updates the slot(s) of program variable `x : τ` in `ρ` to value `v`. -/
def setCtxVar (ρ : SpecEnv) (x : Var) : (τ : Ty) → τ.Val → SpecEnv
  | .int, z => ρ.setInt x z
  | .kleene, b => ρ.setKleene x b
  | .real, r => ρ.setReal (arrSlot x 0) r
  | .realArr n, arr =>
      { ρ with
        realVar := fun k ↦
          if h : k.unpair.1 = x ∧ k.unpair.2 < n.val then arr ⟨k.unpair.2, h.2⟩
          else ρ.realVar k }

/-- Capture-free renaming `φ[w/x]` where `w = freshValTerm b τ` lies at fresh slots `≥ b`. -/
def SpecFormula.renameVal {sig : ExtSig} (x : Var) (τ : Ty) (b : ℕ) (φ : SpecFormula sig) :
    SpecFormula sig :=
  let fI : ℕ → ℕ := fun k ↦ if τ = .int ∧ k = x then b else k
  let fR : ℕ → ℕ := match τ with
    | .real => fun k ↦ if k = arrSlot x 0 then b else k
    | .realArr n => fun k ↦ if k.unpair.1 = x ∧ k.unpair.2 < n.val then b + k.unpair.2 else k
    | _ => id
  let fK : ℕ → ℕ := fun k ↦ if τ = .kleene ∧ k = x then b else k
  φ.renameSlots fI fR fK

theorem eval_renameVal {sig : ExtSig} (I : ExtInterp sig) {x : Var} {τ : Ty} {b : ℕ}
    {φ : SpecFormula sig} (hB : φ.allVarBound ≤ b) (ρ : SpecEnv) (v : τ.Val) :
    (φ.renameVal x τ b).eval I (ρ.setValBlock b v) ↔ φ.eval I (setCtxVar ρ x τ v) := by
  refine eval_renameSlots I φ hB _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k _; split_ifs <;> [exact Or.inr le_rfl; exact Or.inl rfl]
  · intro k _; cases τ with
    | int | kleene => exact Or.inl rfl
    | real => dsimp only; split_ifs <;> [exact Or.inr le_rfl; exact Or.inl rfl]
    | realArr n => dsimp only; split_ifs <;> [exact Or.inr (Nat.le_add_right _ _); exact Or.inl rfl]
  · intro k _; split_ifs <;> [exact Or.inr le_rfl; exact Or.inl rfl]
  · intro k hk; cases τ with
    | int =>
      by_cases hkx : k = x
      · subst hkx; simp [SpecEnv.setValBlock_int, setCtxVar]
      · simp [SpecEnv.setValBlock_int, setCtxVar, hkx, Function.update_of_ne (by omega : k ≠ b)]
    | real | kleene | realArr _ => simp [SpecEnv.setValBlock_real,
      SpecEnv.setValBlock_kleene, SpecEnv.setValBlock_realArr, setCtxVar]
  · intro k hk; cases τ with
    | int | kleene => simp [SpecEnv.setValBlock_int, SpecEnv.setValBlock_kleene, setCtxVar]
    | real =>
      by_cases hkx : k = arrSlot x 0
      · subst hkx; simp [SpecEnv.setValBlock_real,
        setCtxVar]
      · simp [SpecEnv.setValBlock_real, setCtxVar, hkx, Function.update_of_ne (by omega : k ≠ b)]
    | realArr n =>
      by_cases hkx : k.unpair.1 = x ∧ k.unpair.2 < n.val
      · have hcond : b ≤ b + k.unpair.2 ∧ b + k.unpair.2 < b + n.val := ⟨by omega, by omega⟩
        simp only [hkx, and_self, ↓reduceIte, SpecEnv.setValBlock_realArr, setCtxVar, hcond,
          ↓reduceDIte]
        congr 1; exact Fin.ext (by simp)
      · have hnot : ¬ (b ≤ k ∧ k < b + n.val) := by omega
        simp only [hkx, ↓reduceIte, SpecEnv.setValBlock_realArr, setCtxVar, hnot, ↓reduceDIte]
  · intro k hk; cases τ with
    | kleene =>
      by_cases hkx : k = x
      · subst hkx; simp [SpecEnv.setValBlock_kleene, setCtxVar]
      · simp [SpecEnv.setValBlock_kleene,
        setCtxVar, hkx, Function.update_of_ne (by omega : k ≠ b)]
    | int | real | realArr _ => simp [SpecEnv.setValBlock_int, SpecEnv.setValBlock_real,
      SpecEnv.setValBlock_realArr, setCtxVar]

theorem envAgreesWithState_setVar {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) (v : τ.Val) :
    EnvAgreesWithState (σ.setVar hx v) (setCtxVar ρ x τ v) := by
  refine ⟨fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun {y m} hy i ↦ ?_⟩
  · cases τ with
    | int =>
      by_cases hyx : y = x
      · subst hyx; simp [setCtxVar, State.getVar_setVar_self]
      · simp only [setCtxVar, SpecEnv.setInt_intVar, Function.update_of_ne hyx,
          State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.1 hy]
    | real | kleene | realArr _ =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      simp only [setCtxVar, SpecEnv.setReal_intVar, SpecEnv.setKleene_intVar,
        State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.1 hy]
  · cases τ with
    | kleene =>
      by_cases hyx : y = x
      · subst hyx; simp [setCtxVar, State.getVar_setVar_self]
      · simp only [setCtxVar, SpecEnv.setKleene_kleeneVar, Function.update_of_ne hyx,
          State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.1 hy]
    | int | real | realArr _ =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      simp only [setCtxVar, SpecEnv.setInt_kleeneVar, SpecEnv.setReal_kleeneVar,
        State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.1 hy]
  · cases τ with
    | real =>
      by_cases hyx : y = x
      · subst hyx; simp [setCtxVar, State.getVar_setVar_self]
      · have hne : arrSlot y 0 ≠ arrSlot x 0 := fun h ↦ hyx (by
          have := congrArg (fun u ↦ u.unpair.1) h; simpa [arrSlot_def] using this)
        simp only [setCtxVar, SpecEnv.setReal_realVar, Function.update_of_ne hne,
          State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.2.1 hy]
    | int | kleene =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      simp only [setCtxVar, SpecEnv.setInt_realVar, SpecEnv.setKleene_realVar,
        State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.2.1 hy]
    | realArr n =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      have hnot : ¬ ((arrSlot y 0).unpair.1 = x ∧ (arrSlot y 0).unpair.2 < n.val) := by
        simp [arrSlot_def, hyx]
      simp only [setCtxVar, hnot, ↓reduceDIte, State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v,
        hag.2.2.1 hy]
  · cases τ with
    | realArr n =>
      by_cases hyx : y = x
      · subst hyx
        have hnm : n = m := by have := Option.some.inj (hx.symm.trans hy); cases this; rfl
        subst hnm
        have hcond : (arrSlot y i.val).unpair.1 = y ∧ (arrSlot y i.val).unpair.2 < n.val := by
          simp [arrSlot_def, i.isLt]
        dsimp only [setCtxVar]
        rw [dite_eq_left hcond, State.getVar_setVar_self]
        congr 1; exact Fin.ext (by simp [arrSlot_def])
      · have hnot : ¬ ((arrSlot y i.val).unpair.1 = x ∧ (arrSlot y i.val).unpair.2 < n.val) := by
          simp [arrSlot_def, hyx]
        simp only [setCtxVar, hnot, ↓reduceDIte, State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v,
          hag.2.2.2 hy i]
    | int | kleene =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      simp only [setCtxVar, SpecEnv.setInt_realVar, SpecEnv.setKleene_realVar,
        State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.2.2 hy i]
    | real =>
      have hyx : y ≠ x := fun h ↦ by subst h; rw [hx] at hy; cases hy
      have hne : arrSlot y i.val ≠ arrSlot x 0 := fun h ↦ hyx (by
        have := congrArg (fun u ↦ u.unpair.1) h; simpa [arrSlot_def] using this)
      simp only [setCtxVar, SpecEnv.setReal_realVar, Function.update_of_ne hne,
        State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag.2.2.2 hy i]

theorem ctxLookup_append_none {Γ Δ : Ctx} {x : Var} (h : Γ.lookup x = none) :
    (Γ ++ Δ).lookup x = Δ.lookup x := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, σ⟩
    by_cases hxy : x = y
    · simp [Ctx.lookup_cons, hxy] at h
    · simp only [List.cons_append, Ctx.lookup_cons, hxy, ↓reduceIte] at h ⊢
      exact ih h

theorem envAgreesWithState_extend {Γ : Ctx} {σ : State Γ} {ρ : SpecEnv}
    (hag : EnvAgreesWithState σ ρ) {x : Var} (hfresh : x ∉ Γ.dom) {τ : Ty} (v : τ.Val) :
    EnvAgreesWithState (σ.extend x v) (setCtxVar ρ x τ v) := by
  have hlookup_ne : ∀ {y : Var} {σy : Ty}, y ≠ x →
      (Γ ++ [(x, τ)]).lookup y = some σy → Γ.lookup y = some σy := by
    intro y σy hne hy
    cases hΓ : Γ.lookup y with
    | some τ' =>
      rw [Ctx.lookup_append_left hΓ] at hy; rw [hy]
    | none =>
      rw [ctxLookup_append_none hΓ] at hy
      simp [Ctx.lookup_nil, Ctx.lookup_cons, hne] at hy
  refine ⟨fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun {y m} hy i ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      have hτ : τ = .int := by
        rw [ctxLookup_append_none (Ctx.lookup_eq_none_iff_notMem_dom.mpr hfresh)] at hy
        simpa [Ctx.lookup_nil, Ctx.lookup_cons] using hy
      subst hτ
      have hget : (σ.extend y v).getVar hy = v := State.getVar_extend_self σ hfresh v
      rw [hget]; simp [setCtxVar]
    · have hΓ := hlookup_ne hyx hy
      have hget : (σ.extend x v).getVar hy = σ.getVar hΓ := State.getVar_extend_left σ hΓ v
      rw [hget]
      cases τ with
      | int => simp [setCtxVar, Function.update_of_ne hyx, hag.1 hΓ]
      | real | kleene | realArr _ => simp [setCtxVar, hag.1 hΓ]
  · by_cases hyx : y = x
    · subst hyx
      have hτ : τ = .kleene := by
        rw [ctxLookup_append_none (Ctx.lookup_eq_none_iff_notMem_dom.mpr hfresh)] at hy
        simpa [Ctx.lookup_nil, Ctx.lookup_cons] using hy
      subst hτ
      have hget : (σ.extend y v).getVar hy = v := State.getVar_extend_self σ hfresh v
      rw [hget]; simp [setCtxVar]
    · have hΓ := hlookup_ne hyx hy
      have hget : (σ.extend x v).getVar hy = σ.getVar hΓ := State.getVar_extend_left σ hΓ v
      rw [hget]
      cases τ with
      | kleene => simp [setCtxVar, Function.update_of_ne hyx, hag.2.1 hΓ]
      | int | real | realArr _ => simp [setCtxVar, hag.2.1 hΓ]
  · by_cases hyx : y = x
    · subst hyx
      have hτ : τ = .real := by
        rw [ctxLookup_append_none (Ctx.lookup_eq_none_iff_notMem_dom.mpr hfresh)] at hy
        simpa [Ctx.lookup_nil, Ctx.lookup_cons] using hy
      subst hτ
      have hget : (σ.extend y v).getVar hy = v := State.getVar_extend_self σ hfresh v
      rw [hget]; simp [setCtxVar]
    · have hΓ := hlookup_ne hyx hy
      have hget : (σ.extend x v).getVar hy = σ.getVar hΓ := State.getVar_extend_left σ hΓ v
      rw [hget]
      cases τ with
      | real =>
        have hne : arrSlot y 0 ≠ arrSlot x 0 := fun h ↦ hyx (by
          have := congrArg (fun u ↦ u.unpair.1) h; simpa [arrSlot_def] using this)
        simp [setCtxVar, Function.update_of_ne hne, hag.2.2.1 hΓ]
      | int | kleene => simp [setCtxVar, hag.2.2.1 hΓ]
      | realArr n =>
        have hnot : ¬ ((arrSlot y 0).unpair.1 = x ∧ (arrSlot y 0).unpair.2 < n.val) := by
          simp [arrSlot_def, hyx]
        simp only [setCtxVar, hnot, ↓reduceDIte, hag.2.2.1 hΓ]
  · by_cases hyx : y = x
    · subst hyx
      have hτ : τ = .realArr m := by
        rw [ctxLookup_append_none (Ctx.lookup_eq_none_iff_notMem_dom.mpr hfresh)] at hy
        simpa [Ctx.lookup_nil, Ctx.lookup_cons] using hy
      subst hτ
      have hget : (σ.extend y v).getVar hy = v := State.getVar_extend_self σ hfresh v
      rw [hget]
      have hcond : (arrSlot y i.val).unpair.1 = y ∧ (arrSlot y i.val).unpair.2 < m.val := by
        simp [arrSlot_def, i.isLt]
      dsimp only [setCtxVar]; rw [dite_eq_left hcond]
      congr 1; exact Fin.ext (by simp [arrSlot_def])
    · have hΓ := hlookup_ne hyx hy
      have hget : (σ.extend x v).getVar hy = σ.getVar hΓ := State.getVar_extend_left σ hΓ v
      rw [hget]
      cases τ with
      | realArr n =>
        have hnot : ¬ ((arrSlot y i.val).unpair.1 = x ∧ (arrSlot y i.val).unpair.2 < n.val) := by
          simp [arrSlot_def, hyx]
        simp only [setCtxVar, hnot, ↓reduceDIte, hag.2.2.2 hΓ i]
      | int | kleene => simp [setCtxVar, hag.2.2.2 hΓ i]
      | real =>
        have hne : arrSlot y i.val ≠ arrSlot x 0 := fun h ↦ hyx (by
          have := congrArg (fun u ↦ u.unpair.1) h; simpa [arrSlot_def] using this)
        simp [setCtxVar, Function.update_of_ne hne, hag.2.2.2 hΓ i]

end Substitution

/-! ### 2. Context Weakening and Ghost-Frame Preservation -/

section FramePreservation

/-- Relational lifting of a binary relation `R : A → B → Prop` to `PlotkinFlat A` and
`PlotkinFlat B`. -/
def PlotkinRel {A B : Type*} (R : A → B → Prop) (p : PlotkinFlat A)
    (q : PlotkinFlat B) : Prop :=
  (Flat.bot ∈ p ↔ Flat.bot ∈ q) ∧
  (∀ a, Flat.val a ∈ p → ∃ b, Flat.val b ∈ q ∧ R a b) ∧
  (∀ b, Flat.val b ∈ q → ∃ a, Flat.val a ∈ p ∧ R a b)

private lemma plotkinRel_pure {A B : Type*} {R : A → B → Prop} {a : A} {b : B} (h : R a b) :
    PlotkinRel R (PlotkinFlat.pure a) (PlotkinFlat.pure b) :=
  ⟨by simp [PlotkinFlat.mem_pure_iff],
    fun _ ha ↦ ⟨b, by simp [PlotkinFlat.mem_pure_iff], by
      simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at ha; exact ha ▸ h⟩,
    fun _ hb ↦ ⟨a, by simp [PlotkinFlat.mem_pure_iff], by
      simp only [PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hb; exact hb ▸ h⟩⟩

private lemma plotkinRel_ext {A B C D : Type*} {R : A → B → Prop} {R' : C → D → Prop}
    {p : PlotkinFlat A} {q : PlotkinFlat B} {f : A → PlotkinFlat C} {g : B → PlotkinFlat D}
    (hp : PlotkinRel R p q) (hfg : ∀ a b, R a b → PlotkinRel R' (f a) (g b)) :
    PlotkinRel R' (PlotkinFlat.ext f p) (PlotkinFlat.ext g q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_ext_iff]
    constructor
    · rintro (h | ⟨a, ha, hb⟩)
      · exact Or.inl (hp.1.mp h)
      · obtain ⟨b, hb', hr⟩ := hp.2.1 a ha; exact Or.inr ⟨b, hb', (hfg a b hr).1.mp hb⟩
    · rintro (h | ⟨b, hb, hbot⟩)
      · exact Or.inl (hp.1.mpr h)
      · obtain ⟨a, ha', hr⟩ := hp.2.2 b hb; exact Or.inr ⟨a, ha', (hfg a b hr).1.mpr hbot⟩
  · intro c hc; rw [PlotkinFlat.val_mem_ext_iff] at hc
    obtain ⟨a, ha, hfa⟩ := hc; obtain ⟨b, hb, hr⟩ := hp.2.1 a ha
    obtain ⟨d, hd, hr'⟩ := (hfg a b hr).2.1 c hfa
    exact ⟨d, PlotkinFlat.val_mem_ext_iff.mpr ⟨b, hb, hd⟩, hr'⟩
  · intro d hd; rw [PlotkinFlat.val_mem_ext_iff] at hd
    obtain ⟨b, hb, hgb⟩ := hd; obtain ⟨a, ha, hr⟩ := hp.2.2 b hb
    obtain ⟨c, hc, hr'⟩ := (hfg a b hr).2.2 d hgb
    exact ⟨c, PlotkinFlat.val_mem_ext_iff.mpr ⟨a, ha, hc⟩, hr'⟩

private lemma plotkinRel_ext_eq {A C D : Type*} {R : C → D → Prop} {p : PlotkinFlat A}
    {f : A → PlotkinFlat C} {g : A → PlotkinFlat D}
    (hfg : ∀ a, PlotkinRel R (f a) (g a)) :
    PlotkinRel R (PlotkinFlat.ext f p) (PlotkinFlat.ext g p) :=
  plotkinRel_ext ⟨Iff.rfl, fun a ha ↦ ⟨a, ha, rfl⟩, fun a ha ↦ ⟨a, ha, rfl⟩⟩
    fun a _ h ↦ h ▸ hfg a

private lemma plotkinRel_extPair_eq {A B C D : Type*} {R : C → D → Prop}
    {p : PlotkinFlat A} {q : PlotkinFlat B}
    {f : A → B → PlotkinFlat C} {g : A → B → PlotkinFlat D}
    (hfg : ∀ a b, PlotkinRel R (f a b) (g a b)) :
    PlotkinRel R (PlotkinFlat.extPair f p q) (PlotkinFlat.extPair g p q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PlotkinFlat.bot_mem_extPair_iff, PlotkinFlat.bot_mem_extPair_iff]
    refine or_congr_right (or_congr_right (exists₂_congr fun a b ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ (hfg a b).1))
  · intro c hc; rw [PlotkinFlat.val_mem_extPair_iff] at hc
    obtain ⟨a, b, ha, hb, hmem⟩ := hc
    obtain ⟨d, hd, hr⟩ := (hfg a b).2.1 c hmem
    exact ⟨d, PlotkinFlat.val_mem_extPair_iff.mpr ⟨a, b, ha, hb, hd⟩, hr⟩
  · intro d hd; rw [PlotkinFlat.val_mem_extPair_iff] at hd
    obtain ⟨a, b, ha, hb, hmem⟩ := hd
    obtain ⟨c, hc, hr⟩ := (hfg a b).2.2 d hmem
    exact ⟨c, PlotkinFlat.val_mem_extPair_iff.mpr ⟨a, b, ha, hb, hc⟩, hr⟩

private lemma plotkinRel_semcond {C D : Type*} {R : C → D → Prop} {bk : PlotkinFlat Kleene}
    {p₁ q₁ : PlotkinFlat C} {p₂ q₂ : PlotkinFlat D}
    (hp : PlotkinRel R p₁ p₂) (hq : PlotkinRel R q₁ q₂) :
    PlotkinRel R (PlotkinFlat.ext1 PlotkinFlat.semcond bk p₁ q₁)
      (PlotkinFlat.ext1 PlotkinFlat.semcond bk p₂ q₂) := by
  have hsc : ∀ k : Kleene, PlotkinRel R (PlotkinFlat.semcond k p₁ q₁)
      (PlotkinFlat.semcond k p₂ q₂) := fun k ↦ by
    cases k with
    | tt => exact hp
    | ff => exact hq
    | uu => exact ⟨by simp [PlotkinFlat.semcond_uu],
      by simp [PlotkinFlat.semcond_uu],
        by simp [PlotkinFlat.semcond_uu]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [PlotkinFlat.bot_mem_ext1_iff, PlotkinFlat.bot_mem_ext1_iff]
    exact or_congr_right (exists_congr fun k ↦ and_congr_right fun _ ↦ (hsc k).1)
  · intro c hc; rw [PlotkinFlat.val_mem_ext1_iff] at hc
    obtain ⟨k, hk, hmem⟩ := hc
    obtain ⟨d, hd, hr⟩ := (hsc k).2.1 c hmem
    exact ⟨d, PlotkinFlat.val_mem_ext1_iff.mpr ⟨k, hk, hd⟩, hr⟩
  · intro d hd; rw [PlotkinFlat.val_mem_ext1_iff] at hd
    obtain ⟨k, hk, hmem⟩ := hd
    obtain ⟨c, hc, hr⟩ := (hsc k).2.2 d hmem
    exact ⟨c, PlotkinFlat.val_mem_ext1_iff.mpr ⟨k, hk, hc⟩, hr⟩

private lemma plotkinRel_whileLfp {A B : Type*} {R : A → B → Prop}
    {b₁ : A → PlotkinFlat Kleene} {b₂ : B → PlotkinFlat Kleene}
    {S₁ : A → PlotkinFlat A} {S₂ : B → PlotkinFlat B}
    (hb : ∀ a b, R a b → b₁ a = b₂ b) (hS : ∀ a b, R a b → PlotkinRel R (S₁ a) (S₂ b))
    {a₀ : A} {b₀ : B} (h0 : R a₀ b₀) :
    PlotkinRel R (PlotkinFlat.whileLfp b₁ S₁ a₀) (PlotkinFlat.whileLfp b₂ S₂ b₀) := by
  have hiter : ∀ n a b, R a b →
      PlotkinRel R (PlotkinFlat.whileIter b₁ S₁ n a) (PlotkinFlat.whileIter b₂ S₂ n b) := by
    intro n; induction n with
    | zero => intro _ _ _; exact ⟨by simp [PlotkinFlat.whileIter_zero],
        by simp [PlotkinFlat.whileIter_zero],
          by simp [PlotkinFlat.whileIter_zero]⟩
    | succ n ih =>
      intro a b hr
      change PlotkinRel R (PlotkinFlat.whileOp b₁ S₁ (PlotkinFlat.whileIter b₁ S₁ n) a)
        (PlotkinFlat.whileOp b₂ S₂ (PlotkinFlat.whileIter b₂ S₂ n) b)
      rw [PlotkinFlat.whileOp_def, PlotkinFlat.whileOp_def, hb a b hr]
      exact plotkinRel_semcond (plotkinRel_ext (hS a b hr) ih) (plotkinRel_pure hr)
  refine ⟨?_, ?_, ?_⟩
  · rw [PlotkinFlat.bot_mem_whileLfp_iff, PlotkinFlat.bot_mem_whileLfp_iff]
    exact forall_congr' fun n ↦ (hiter n a₀ b₀ h0).1
  · intro a ha; rw [PlotkinFlat.val_mem_whileLfp_iff] at ha
    obtain ⟨n, hn⟩ := ha; obtain ⟨b, hb', hr⟩ := (hiter n a₀ b₀ h0).2.1 a hn
    exact ⟨b, PlotkinFlat.val_mem_whileLfp_iff.mpr ⟨n, hb'⟩, hr⟩
  · intro b hb'; rw [PlotkinFlat.val_mem_whileLfp_iff] at hb'
    obtain ⟨n, hn⟩ := hb'; obtain ⟨a, ha, hr⟩ := (hiter n a₀ b₀ h0).2.2 b hn
    exact ⟨a, PlotkinFlat.val_mem_whileLfp_iff.mpr ⟨n, ha⟩, hr⟩

/-- Context inclusion: every typing binding in `Γ` is preserved in `Γ'`. -/
def CtxSub (Γ Γ' : Ctx) : Prop :=
  ∀ {x : Var} {τ : Ty}, Γ.lookup x = some τ → Γ'.lookup x = some τ

/-- Two states over `Γ` and `Γ'` agree on every variable typed in `Γ`. -/
def StatesAgreeOn {Γ Γ' : Ctx} (hsub : CtxSub Γ Γ') (σ : State Γ) (σ' : State Γ') :
    Prop :=
  ∀ {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ), σ'.getVar (hsub hx) = σ.getVar hx

theorem ctxLookup_of_exists_append {Γ Γ' : Ctx} (h : ∃ Δ, Γ' = Γ ++ Δ)
    {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) : Γ'.lookup x = some τ := by
  rcases h with ⟨Δ, rfl⟩; exact Ctx.lookup_append_left hx

private lemma hasType_weaken_ctxSub {sig : ExtSig} {Γ Γ' : Ctx} (hsub : CtxSub Γ Γ')
    {t : Term sig} {τ : Ty} (ht : HasType Γ t τ) : HasType Γ' t τ := by
  induction ht with
  | intLit k => exact .intLit k
  | kleeneLit b => exact .kleeneLit b
  | var hx => exact .var (hsub hx)
  | arrLit hn _ ih => exact .arrLit hn ih
  | arrGet _ _ ihm iht => exact .arrGet ihm iht
  | binOp hop _ _ ih1 ih2 => exact .binOp hop ih1 ih2
  | unOp hop _ ih => exact .unOp hop ih
  | callF hlen _ ih => exact .callF hlen ih
  | callG hlen _ ih => exact .callG hlen ih
  | choose _ ih => exact .choose ih
  | kond _ _ _ ihb ihu ihv => exact .kond ihb ihu ihv

private lemma evalArgsTuple_congr {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx}
    (σ : State Γ) (σ' : State Γ') :
    ∀ (tys : List InputTy) (args : List (Term sig)) (hlen : args.length = tys.length)
      (ha : ∀ i : Fin args.length, HasType Γ args[i] (tys[i.1]'(hlen ▸ i.2)).toTy)
      (ha' : ∀ i : Fin args.length, HasType Γ' args[i] (tys[i.1]'(hlen ▸ i.2)).toTy),
      (∀ i : Fin args.length, evalTerm I args[i] (ha' i) σ' = evalTerm I args[i] (ha i) σ) →
      evalArgsTuple I tys args hlen ha' σ' = evalArgsTuple I tys args hlen ha σ
  | [], [], _, _, _, _ => by rw [evalArgsTuple_nil, evalArgsTuple_nil]
  | _ :: rest, a :: as, hlen, ha, ha', hcongr => by
    have h0 : evalTerm I a (ha' ⟨0, by simp⟩) σ' = evalTerm I a (ha ⟨0, by simp⟩) σ :=
      hcongr ⟨0, by simp⟩
    rw [evalArgsTuple_cons, evalArgsTuple_cons, h0,
      evalArgsTuple_congr I σ σ' rest as (by simpa using hlen)
        (fun i ↦ ha ⟨i.1 + 1, by simp [i.isLt]⟩) (fun i ↦ ha' ⟨i.1 + 1, by simp [i.isLt]⟩)
        (fun i ↦ hcongr ⟨i.1 + 1, by simp [i.isLt]⟩)]
  | [], _ :: _, hlen, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _ => absurd hlen (by simp)

private lemma evalTerm_of_statesAgreeOn {sig : ExtSig} (I : ExtInterp sig) {Γ Γ' : Ctx}
    (hsub : CtxSub Γ Γ') {σ : State Γ} {σ' : State Γ'} (hag : StatesAgreeOn hsub σ σ')
    {t : Term sig} {τ : Ty} (ht : HasType Γ t τ) (ht' : HasType Γ' t τ) :
    evalTerm I t ht' σ' = evalTerm I t ht σ := by
  induction ht with
  | intLit k => simp
  | kleeneLit b => simp
  | var hx =>
    cases ht' with | var hx' => rw [evalTerm_var I hx', evalTerm_var I hx, hag hx]
  | arrLit hn hts ih =>
    cases ht' with | arrLit hn' hts' =>
      rw [evalTerm_arrLit I hn' hts', evalTerm_arrLit I hn hts]
      congr 1; funext i; exact ih _ (List.getElem_mem i.isLt) _
  | arrGet hm ht0 ihm iht =>
    cases ht' with | arrGet hm' ht0' =>
      have hne : _ = _ := HasType.unique (hasType_weaken_ctxSub hsub ht0) ht0'
      cases hne; rw [evalTerm_arrGet I hm' ht0', evalTerm_arrGet I hm ht0, ihm hm', iht ht0']
  | binOp hop h1 h2 ih1 ih2 =>
    cases ht' with | binOp hop' h1' h2' =>
      have hτ : _ = _ := HasType.unique (hasType_weaken_ctxSub hsub h1) h1'
      cases hτ; rw [evalTerm_binOp I hop' h1' h2', evalTerm_binOp I hop h1 h2, ih1 h1', ih2 h2']
  | unOp hop h1 ih1 =>
    cases ht' with | unOp hop' h1' =>
      have hτ : _ = _ := HasType.unique (hasType_weaken_ctxSub hsub h1) h1'
      cases hτ; rw [evalTerm_unOp I hop' h1', evalTerm_unOp I hop h1, ih1 h1']
  | callF hlen hargs ih =>
    cases ht' with | callF hlen' hargs' =>
      rw [evalTerm_callF I hlen' hargs', evalTerm_callF I hlen hargs,
        evalArgsTuple_congr I σ σ' _ _ hlen hargs hargs' (fun i ↦ ih i (hargs' i))]
  | callG hlen hargs ih =>
    cases ht' with | callG hlen' hargs' =>
      rw [evalTerm_callG I hlen' hargs', evalTerm_callG I hlen hargs,
        evalArgsTuple_congr I σ σ' _ _ hlen hargs hargs' (fun i ↦ ih i (hargs' i))]
  | choose hbs ih =>
    cases ht' with | choose hbs' =>
      rw [evalTerm_choose I hbs', evalTerm_choose I hbs]
      congr 1; congr 1; funext i; exact ih _ (List.getElem_mem i.isLt) _
  | kond hb hu hv ihb ihu ihv =>
    cases ht' with | kond hb' hu' hv' =>
      rw [evalTerm_kond I hb' hu' hv', evalTerm_kond I hb hu hv, ihb hb', ihu hu', ihv hv']

theorem cmdWellFormed_ctxSub {sig : ExtSig} {S : Cmd sig}
    {Γ Γ₁ Γ' Γ₁' : Ctx} (hS : CmdWellFormed Γ S Γ₁) (hS' : CmdWellFormed Γ' S Γ₁')
    (hsub : CtxSub Γ Γ') : CtxSub Γ₁ Γ₁' := by
  induction hS generalizing Γ' Γ₁' with
  | skip _ | assign _ _ | arrAssign _ _ _ | ite _ _ _ _ _ | whileLoop _ _ _ =>
    cases hS'; exact hsub
  | @letDecl Γ x τ t hfresh _ =>
    cases hS' with
    | letDecl hfresh' _ =>
      intro y τy hy
      cases hΓ : Γ.lookup y with
      | some τ₀ =>
        rw [Ctx.lookup_append_left hΓ] at hy; cases hy
        exact Ctx.lookup_append_left (hsub hΓ)
      | none =>
        rw [ctxLookup_append_none hΓ] at hy
        by_cases hyx : y = x
        · subst hyx; simp only [Ctx.lookup_cons, ↓reduceIte,
          Option.some.injEq] at hy
          subst hy; exact Ctx.lookup_concat_self hfresh'
        · simp [Ctx.lookup_nil, Ctx.lookup_cons, hyx] at hy
  | seq h1 h2 ih1 ih2 =>
    cases hS' with | seq h1' h2' => exact ih2 h2' (ih1 h1' hsub)

private lemma cmdWellFormed_dom_diff_disjoint {sig : ExtSig} {S : Cmd sig}
    {Γ Γ₁ Γ' Γ₁' : Ctx} (hS : CmdWellFormed Γ S Γ₁) (hS' : CmdWellFormed Γ' S Γ₁') :
    ∀ y, y ∈ Γ₁.dom → y ∉ Γ.dom → y ∉ Γ'.dom := by
  induction hS generalizing Γ' Γ₁' with
  | skip _ | assign _ _ | arrAssign _ _ _ | ite _ _ _ _ _ | whileLoop _ _ _ =>
    intro y h1 h2; exact absurd h1 h2
  | letDecl hfresh _ =>
    cases hS' with
    | letDecl hfresh' _ =>
      intro y h1 h2
      simp only [Ctx.dom_def, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at h1
      rcases h1 with h1 | rfl
      · exact absurd h1 h2
      · exact hfresh'
  | @seq Γ Γ₁ Γ₂ S₁ S₂ h1 h2 ih1 ih2 =>
    cases hS' with
    | seq h1' h2' =>
      intro y hy2 hy0
      by_cases hy1 : y ∈ Γ₁.dom
      · exact ih1 h1' y hy1 hy0
      · intro hy'
        obtain ⟨Δ', hΔ'⟩ := h1'.exists_append
        exact ih2 h2' y hy2 hy1
          (by rw [hΔ', Ctx.dom_def, List.map_append, List.mem_append]; exact Or.inl hy')

theorem evalCmd_rel_of_ctxSub {sig : ExtSig} (I : ExtInterp sig) {S : Cmd sig}
    {Γ Γ₁ Γ' Γ₁' : Ctx} (hS : CmdWellFormed Γ S Γ₁) (hS' : CmdWellFormed Γ' S Γ₁')
    (hsub : CtxSub Γ Γ') {σ : State Γ} {σ' : State Γ'} (hag : StatesAgreeOn hsub σ σ') :
    PlotkinRel
      (fun (γ : State Γ₁) (γ' : State Γ₁') ↦
        StatesAgreeOn (cmdWellFormed_ctxSub hS hS' hsub) γ γ' ∧
        ∀ (y : Var) (τy : Ty), y ∉ Γ.dom → ∀ (hy : Γ'.lookup y = some τy),
          γ'.getVar (ctxLookup_of_exists_append hS'.exists_append hy) = σ'.getVar hy)
      (evalCmd I S hS σ) (evalCmd I S hS' σ') := by
  induction hS generalizing Γ' Γ₁' with
  | skip _ =>
    cases hS'; rw [evalCmd_skip, evalCmd_skip]
    exact plotkinRel_pure ⟨hag, fun _ _ _ _ ↦ rfl⟩
  | @assign Γ x t τ ht hx =>
    cases hS' with
    | @assign _ _ _ τ' ht' hx' =>
      have hτ : τ' = τ := Option.some.inj (hx'.symm.trans (hsub hx))
      subst hτ
      rw [evalCmd_assign I ht hx, evalCmd_assign I ht' hx',
        evalTerm_of_statesAgreeOn I hsub hag ht ht']
      refine plotkinRel_ext_eq fun v ↦ plotkinRel_pure ⟨fun {y σy} hy ↦ ?_, fun y τy hyn hy ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx; have hσ : σy = τ' := Option.some.inj (hy.symm.trans hx); subst hσ
          simp [State.getVar_setVar_self]
        · rw [State.getVar_setVar_ne σ' hx' (hsub hy) (Ne.symm hyx) v,
            State.getVar_setVar_ne σ hx hy (Ne.symm hyx) v, hag hy]
      · have hyx : y ≠ x := fun h ↦ hyn (h ▸ mem_dom_of_lookup_eq_some hx)
        exact State.getVar_setVar_ne σ' hx' hy (Ne.symm hyx) v
  | @arrAssign Γ x m t n hm ht hx =>
    cases hS' with
    | @arrAssign _ _ _ _ n' hm' ht' hx' =>
      have hn : n' = n := by have := Option.some.inj (hx'.symm.trans (hsub hx)); cases this; rfl
      subst hn
      rw [evalCmd_arrAssign I hm ht hx, evalCmd_arrAssign I hm' ht' hx',
        evalTerm_of_statesAgreeOn I hsub hag hm hm',
        evalTerm_of_statesAgreeOn I hsub hag ht ht', hag hx]
      refine plotkinRel_extPair_eq fun k r ↦ plotkinRel_ext_eq fun a' ↦
        plotkinRel_pure ⟨fun {y σy} hy ↦ ?_, fun y τy hyn hy ↦ ?_⟩
      · by_cases hyx : y = x
        · subst hyx
          have hσ : σy = .realArr n' := Option.some.inj (hy.symm.trans hx); subst hσ
          simp [State.getVar_setVar_self]
        · rw [State.getVar_setVar_ne σ' hx' (hsub hy) (Ne.symm hyx) a',
            State.getVar_setVar_ne σ hx hy (Ne.symm hyx) a', hag hy]
      · have hyx : y ≠ x := fun h ↦ hyn (h ▸ mem_dom_of_lookup_eq_some hx)
        exact State.getVar_setVar_ne σ' hx' hy (Ne.symm hyx) a'
  | @letDecl Γ x τ t hfresh ht =>
    cases hS' with
    | letDecl hfresh' ht' =>
      rw [evalCmd_letDecl I hfresh ht, evalCmd_letDecl I hfresh' ht',
        evalTerm_of_statesAgreeOn I hsub hag ht ht']
      refine plotkinRel_ext_eq fun v ↦ plotkinRel_pure ⟨fun {y σy} hy ↦ ?_, fun y τy _ hy ↦ ?_⟩
      · cases hΓ : Γ.lookup y with
        | some τ₀ =>
          rw [Ctx.lookup_append_left hΓ] at hy; cases hy
          have h1 : (σ'.extend x v).getVar _ = σ'.getVar (hsub hΓ) :=
            State.getVar_extend_left σ' (hsub hΓ) v
          have h2 : (σ.extend x v).getVar _ = σ.getVar hΓ := State.getVar_extend_left σ hΓ v
          exact h1.trans ((hag hΓ).trans h2.symm)
        | none =>
          have hy' := hy
          rw [ctxLookup_append_none hΓ] at hy'
          by_cases hyx : y = x
          · subst hyx; simp only [Ctx.lookup_cons, ↓reduceIte,
            Option.some.injEq] at hy'
            subst hy'
            have h1 : (σ'.extend y v).getVar _ = v := State.getVar_extend_self σ' hfresh' v
            have h2 : (σ.extend y v).getVar _ = v := State.getVar_extend_self σ hfresh v
            exact h1.trans h2.symm
          · simp [Ctx.lookup_nil, Ctx.lookup_cons, hyx] at hy'
      · exact State.getVar_extend_left σ' hy v
  | @seq Γ Γ₁ Γ₂ S₁ S₂ h1 h2 ih1 ih2 =>
    cases hS' with
    | seq h1' h2' =>
      rw [evalCmd_seq I h1 h2, evalCmd_seq I h1' h2']
      refine plotkinRel_ext (ih1 h1' hsub hag) fun γ₁ γ₁' ⟨hag1, hfr1⟩ ↦ ?_
      have h2r := ih2 h2' (cmdWellFormed_ctxSub h1 h1' hsub) hag1
      refine ⟨h2r.1, fun γ₂ hγ₂ ↦ ?_, fun γ₂' hγ₂' ↦ ?_⟩
      · obtain ⟨γ₂', hmem, hag2, hfr2⟩ := h2r.2.1 γ₂ hγ₂
        refine ⟨γ₂', hmem, hag2, fun y τy hyn hy ↦ ?_⟩
        have hy1 : y ∉ Γ₁.dom := fun h ↦
          cmdWellFormed_dom_diff_disjoint h1 h1' y h hyn (mem_dom_of_lookup_eq_some hy)
        exact (hfr2 y τy hy1 (ctxLookup_of_exists_append h1'.exists_append hy)).trans
          (hfr1 y τy hyn hy)
      · obtain ⟨γ₂, hmem, hag2, hfr2⟩ := h2r.2.2 γ₂' hγ₂'
        refine ⟨γ₂, hmem, hag2, fun y τy hyn hy ↦ ?_⟩
        have hy1 : y ∉ Γ₁.dom := fun h ↦
          cmdWellFormed_dom_diff_disjoint h1 h1' y h hyn (mem_dom_of_lookup_eq_some hy)
        exact (hfr2 y τy hy1 (ctxLookup_of_exists_append h1'.exists_append hy)).trans
          (hfr1 y τy hyn hy)
  | @ite Γ Γ₁ Γ₂ b S₁ S₂ hb h1 h2 ih1 ih2 =>
    cases hS' with
    | ite hb' h1' h2' =>
      rw [evalCmd_ite I hb h1 h2, evalCmd_ite I hb' h1' h2',
        evalTerm_of_statesAgreeOn I hsub hag hb hb']
      refine plotkinRel_semcond
        (plotkinRel_ext (ih1 h1' hsub hag) fun γ γ' ⟨hag1, hfr1⟩ ↦
          plotkinRel_pure ⟨fun {y σy} hy ↦ ?_, fun y τy hyn hy ↦ ?_⟩)
        (plotkinRel_ext (ih2 h2' hsub hag) fun γ γ' ⟨hag2, hfr2⟩ ↦
          plotkinRel_pure ⟨fun {y σy} hy ↦ ?_, fun y τy hyn hy ↦ ?_⟩)
      · rw [State.restrictEq_getVar h1'.exists_append γ' (hsub hy)
            (ctxLookup_of_exists_append h1'.exists_append (hsub hy)),
          State.restrictEq_getVar h1.exists_append γ hy
            (ctxLookup_of_exists_append h1.exists_append hy)]
        exact hag1 (ctxLookup_of_exists_append h1.exists_append hy)
      · rw [State.restrictEq_getVar h1'.exists_append γ' hy
            (ctxLookup_of_exists_append h1'.exists_append hy)]
        exact hfr1 y τy hyn hy
      · rw [State.restrictEq_getVar h2'.exists_append γ' (hsub hy)
            (ctxLookup_of_exists_append h2'.exists_append (hsub hy)),
          State.restrictEq_getVar h2.exists_append γ hy
            (ctxLookup_of_exists_append h2.exists_append hy)]
        exact hag2 (ctxLookup_of_exists_append h2.exists_append hy)
      · rw [State.restrictEq_getVar h2'.exists_append γ' hy
            (ctxLookup_of_exists_append h2'.exists_append hy)]
        exact hfr2 y τy hyn hy
  | @whileLoop Γ Γ₁ b S hb hS ih =>
    cases hS' with
    | whileLoop hb' hS' =>
      rw [evalCmd_whileLoop I hb hS, evalCmd_whileLoop I hb' hS']
      let Rinv : State Γ → State Γ' → Prop := fun δ δ' ↦
        StatesAgreeOn hsub δ δ' ∧
        ∀ (y : Var) (τy : Ty), y ∉ Γ.dom → ∀ (hy : Γ'.lookup y = some τy),
          δ'.getVar hy = σ'.getVar hy
      exact plotkinRel_whileLfp (R := Rinv)
        (fun δ δ' hr ↦ (evalTerm_of_statesAgreeOn I hsub hr.1 hb hb').symm)
        (fun δ δ' hr ↦
          plotkinRel_ext (ih hS' hsub hr.1) fun γ γ' ⟨hag1, hfr1⟩ ↦
            plotkinRel_pure ⟨fun {y σy} hy ↦ by
              rw [State.restrictEq_getVar hS'.exists_append γ' (hsub hy)
                  (ctxLookup_of_exists_append hS'.exists_append (hsub hy)),
                State.restrictEq_getVar hS.exists_append γ hy
                  (ctxLookup_of_exists_append hS.exists_append hy)]
              exact hag1 (ctxLookup_of_exists_append hS.exists_append hy),
              fun y τy hyn hy ↦ by
                rw [State.restrictEq_getVar hS'.exists_append γ' hy
                  (ctxLookup_of_exists_append hS'.exists_append hy)]
                exact (hfr1 y τy hyn hy).trans (hr.2 y τy hyn hy)⟩)
        ⟨hag, fun _ _ _ _ ↦ rfl⟩


end FramePreservation

end Papers.arxiv_1608_05787
