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

public import Papers.arxiv_1608_05787.SemanticsHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1.4 and 5.3 Command Abbreviations (`intMulCmd`, `realPowCmd`, `intToRealCmd`)

Formalizes the scoped command abbreviations from Sections 5.1.4 and 5.3 of `arXiv:1608.05787v10`
(`lmcs_final.tex` lines 1556–1596 and 2136–2146):

- `intMulCmd` (`y :≡ m₁ × m₂`), with exact multi-valued semantic equation `evalCmd_intMulCmd`.
- `realPowCmd` (`y :≡ u ^ m`), with deterministic semantic equation `evalCmd_realPowCmd_pure`.
- `intToRealCmd` (`x :≡ real(z)`), with exact semantic equation `evalCmd_intToRealCmd`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 4. Section 5.1.4 Command Abbreviations (`intMulCmd`, `realPowCmd`, `intToRealCmd`) -/

/-- Section 5.1.4 integer multiplication command abbreviation `y :≡ m₁ × m₂` (`lmcs_final.tex`
lines 1556–1563). Uses three fresh local variables `x₁, x₂, k` inside `Cmd.scope`. -/
def intMulCmd {sig : ExtSig} (Γ : Ctx) (y : Var) (m₁ m₂ : Term sig) : Cmd sig :=
  let x₁ := freshVar Γ 0
  let x₂ := freshVar Γ 1
  let k := freshVar Γ 2
  Cmd.scope <|
    .seq (.letDecl x₁ .int m₁) <|
    .seq (.letDecl x₂ .int m₂) <|
    .seq (.letDecl k .int (.intLit 0)) <|
    .seq (.assign y (.intLit 0)) <|
      .ite (.binOp .intLe (.intLit 0) (.var x₂))
        (.whileLoop (.binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var x₂))
          (.seq (.assign y (.binOp .add (.var y) (.var x₁)))
            (.assign k (.binOp .add (.var k) (.intLit 1)))))
        (.whileLoop (.binOp .intLe (.binOp .add (.var x₂) (.intLit 1)) (.var k))
          (.seq (.assign y ((Term.var y).sub (.var x₁)))
            (.assign k ((Term.var k).sub (.intLit 1)))))

theorem intMulCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {y : Var} {m₁ m₂ : Term sig}
    (hy : Γ.lookup y = some .int) (hm₁ : HasType Γ m₁ .int) (hm₂ : HasType Γ m₂ .int) :
    CmdWellFormed Γ (intMulCmd Γ y m₁ m₂) Γ := by
  let x₁ := freshVar Γ 0
  let x₂ := freshVar Γ 1
  let k := freshVar Γ 2
  let Γ₁ := Γ ++ [(x₁, .int)]
  let Γ₂ := Γ₁ ++ [(x₂, .int)]
  let Γ₃ := Γ₂ ++ [(k, .int)]
  have hx₁ : x₁ ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hx₂ : x₂ ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hk : k ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hly : Γ₃.lookup y = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
  have hlx₁ : Γ₃.lookup x₁ = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hx₁))
  have hlx₂ : Γ₃.lookup x₂ = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_concat_self hx₂)
  have hlk : Γ₃.lookup k = some .int := Ctx.lookup_concat_self hk
  refine .ite (Γ₁ := Γ₃) (.kleeneLit .tt) ?_ (.skip Γ)
  refine .seq (.letDecl hx₁ hm₁) <|
    .seq (.letDecl hx₂ (hm₂.weaken (Δ := [(x₁, .int)]))) <|
    .seq (.letDecl hk (.intLit 0)) <|
    .seq (.assign (.intLit 0) hly) <|
    .ite (Γ₁ := Γ₃) (Γ₂ := Γ₃) (.binOp .intLe (.intLit 0) (.var hlx₂)) ?_ ?_
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlx₂))
      (.seq (.assign (.binOp .addInt (.var hly) (.var hlx₁)) hly)
        (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk))
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlx₂) (.intLit 1)) (.var hlk))
      (.seq (.assign (HasType.sub_int (.var hly) (.var hlx₁)) hly)
        (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk))

/-- Exact semantic equation of `intMulCmd` (`lmcs_final.tex` lines 1577–1581), including arbitrary
multi-valued terms `m₁, m₂` and `⊥` propagation. -/
theorem evalCmd_intMulCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {y : Var}
    {m₁ m₂ : Term sig} (hy : Γ.lookup y = some .int)
    (hm₁ : HasType Γ m₁ .int) (hm₂ : HasType Γ m₂ .int) (σ : State Γ) :
    evalCmd I (intMulCmd Γ y m₁ m₂) (intMulCmd_wellFormed hy hm₁ hm₂) σ =
      PlotkinFlat.extPair (fun a b ↦ PlotkinFlat.pure (σ.setVar hy (a * b)))
        (evalTerm I m₁ hm₁ σ) (evalTerm I m₂ hm₂ σ) := by
  let x₁ := freshVar Γ 0
  let x₂ := freshVar Γ 1
  let k := freshVar Γ 2
  let Γ₁ := Γ ++ [(x₁, .int)]
  let Γ₂ := Γ₁ ++ [(x₂, .int)]
  let Γ₃ := Γ₂ ++ [(k, .int)]
  have hx₁ : x₁ ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hx₂ : x₂ ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hk : k ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hly : Γ₃.lookup y = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
  have hlx₁ : Γ₃.lookup x₁ = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hx₁))
  have hlx₂ : Γ₃.lookup x₂ = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_concat_self hx₂)
  have hlk : Γ₃.lookup k = some .int := Ctx.lookup_concat_self hk
  have hyx₁ : y ≠ x₁ := (freshVar_ne_of_lookup hy 0).symm
  have hyx₂ : y ≠ x₂ := (freshVar_ne_of_lookup hy 1).symm
  have hyk : y ≠ k := (freshVar_ne_of_lookup hy 2).symm
  have hx₁k : x₁ ≠ k := freshVar_ne_of_ne Γ (by decide)
  have hx₂k : x₂ ≠ k := freshVar_ne_of_ne Γ (by decide)
  -- Helper: positive multiplication loop
  let bPos : Term sig := .binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var x₂)
  let sPos : Cmd sig :=
    .seq (.assign y (.binOp .add (.var y) (.var x₁)))
      (.assign k (.binOp .add (.var k) (.intLit 1)))
  have hbPos : HasType Γ₃ bPos .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlx₂)
  have hsPos : CmdWellFormed Γ₃ sPos Γ₃ :=
    .seq (.assign (.binOp .addInt (.var hly) (.var hlx₁)) hly)
      (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk)
  have hpos_loop : ∀ (n : ℕ) (δ : State Γ₃),
      δ.getVar hlx₂ - δ.getVar hlk = (n : ℤ) →
      evalCmd I (.whileLoop bPos sPos) (.whileLoop hbPos hsPos) δ =
        PlotkinFlat.pure
          ((δ.setVar hly (δ.getVar hly + (n : ℤ) * δ.getVar hlx₁)).setVar hlk (δ.getVar hlx₂)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd
      have hbff : evalTerm I bPos hbPos δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlx₂)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlx₂ δ)]
        have hnot : ¬ (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlx₂ : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsPos hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlx₂ : ℤ) := by
        push_cast at hd; linarith
      simp only [Nat.cast_zero, zero_mul, add_zero, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd
      let δ₁ := (δ.setVar hly (δ.getVar hly + δ.getVar hlx₁)).setVar hlk (δ.getVar hlk + 1)
      have hbtt : evalTerm I bPos hbPos δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlx₂)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlx₂ δ)]
        have hle : (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlx₂ : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sPos hsPos δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hly
              (evalTerm_add_int I (.var hly) (.var hlx₁) (evalTerm_var I hly δ)
                (evalTerm_var I hlx₁ δ))),
          evalCmd_assign_pure I hlk
            (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [State.getVar_setVar_ne _ hly hlk hyk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hx₂1 : δ₁.getVar hlx₂ = δ.getVar hlx₂ := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlx₂ hx₂k.symm,
          State.getVar_setVar_ne _ hly hlx₂ hyx₂]
      have hx₁1 : δ₁.getVar hlx₁ = δ.getVar hlx₁ := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlx₁ hx₁k.symm,
          State.getVar_setVar_ne _ hly hlx₁ hyx₁]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk + 1 := State.getVar_setVar_self _ hlk _
      have hy1 : δ₁.getVar hly = δ.getVar hly + δ.getVar hlx₁ := by
        rw [State.getVar_setVar_ne _ hlk hly hyk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hx₂1, hk1]; push_cast at hd; linarith), hx₂1, hx₁1, hy1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hly hyk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 2; push_cast; ring
  let bNeg : Term sig := .binOp .intLe (.binOp .add (.var x₂) (.intLit 1)) (.var k)
  let sNeg : Cmd sig :=
    .seq (.assign y ((Term.var y).sub (.var x₁)))
      (.assign k ((Term.var k).sub (.intLit 1)))
  have hbNeg : HasType Γ₃ bNeg .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlx₂) (.intLit 1)) (.var hlk)
  have hsNeg : CmdWellFormed Γ₃ sNeg Γ₃ :=
    .seq (.assign (HasType.sub_int (.var hly) (.var hlx₁)) hly)
      (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk)
  have hneg_loop : ∀ (n : ℕ) (δ : State Γ₃),
      δ.getVar hlk - δ.getVar hlx₂ = (n : ℤ) →
      evalCmd I (.whileLoop bNeg sNeg) (.whileLoop hbNeg hsNeg) δ =
        PlotkinFlat.pure
          ((δ.setVar hly (δ.getVar hly - (n : ℤ) * δ.getVar hlx₁)).setVar hlk (δ.getVar hlx₂)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd
      have hbff : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlx₂) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlx₂) (.intLit 1) (evalTerm_var I hlx₂ δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hnot : ¬ (δ.getVar hlx₂ : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsNeg hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlx₂ : ℤ) := by
        push_cast at hd; linarith
      simp only [Nat.cast_zero, zero_mul, sub_zero, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd
      let δ₁ := (δ.setVar hly (δ.getVar hly - δ.getVar hlx₁)).setVar hlk (δ.getVar hlk - 1)
      have hbtt : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlx₂) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlx₂) (.intLit 1) (evalTerm_var I hlx₂ δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hle : (δ.getVar hlx₂ : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sNeg hsNeg δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hly
              (evalTerm_sub_int I (.var hly) (.var hlx₁) (evalTerm_var I hly δ)
                (evalTerm_var I hlx₁ δ))),
          evalCmd_assign_pure I hlk
            (evalTerm_sub_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [State.getVar_setVar_ne _ hly hlk hyk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hx₂1 : δ₁.getVar hlx₂ = δ.getVar hlx₂ := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlx₂ hx₂k.symm,
          State.getVar_setVar_ne _ hly hlx₂ hyx₂]
      have hx₁1 : δ₁.getVar hlx₁ = δ.getVar hlx₁ := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlx₁ hx₁k.symm,
          State.getVar_setVar_ne _ hly hlx₁ hyx₁]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk - 1 := State.getVar_setVar_self _ hlk _
      have hy1 : δ₁.getVar hly = δ.getVar hly - δ.getVar hlx₁ := by
        rw [State.getVar_setVar_ne _ hlk hly hyk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hx₂1, hk1]; push_cast at hd; linarith), hx₂1, hx₁1, hy1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hly hyk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 2; push_cast; ring
  let bodyIte : Cmd sig :=
    .ite (.binOp .intLe (.intLit 0) (.var x₂)) (.whileLoop bPos sPos) (.whileLoop bNeg sNeg)
  have hbodyIte : CmdWellFormed Γ₃ bodyIte Γ₃ :=
    .ite (.binOp .intLe (.intLit 0) (.var hlx₂)) (.whileLoop hbPos hsPos) (.whileLoop hbNeg hsNeg)
  have hbody_eval : ∀ (a b : ℤ),
      let δ0 : State Γ₃ := (((σ.extend x₁ a).extend x₂ b).extend k (0 : ℤ)).setVar hly 0
      PlotkinFlat.ext
        (fun γ ↦ PlotkinFlat.pure (State.restrictEq ⟨[(x₁, .int), (x₂, .int), (k, .int)], by
          simp [Γ₃, Γ₂, Γ₁]⟩ γ))
        (evalCmd I bodyIte hbodyIte δ0) = PlotkinFlat.pure (σ.setVar hy (a * b)) := by
    intro a b δ0
    have hrest_eq : ∀ (γ : State Γ₃),
        State.restrictEq ⟨[(x₁, .int), (x₂, .int), (k, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩ γ =
          State.restrictEq ⟨[(x₁, .int)], rfl⟩
            (State.restrictEq ⟨[(x₂, .int)], rfl⟩ (State.restrictEq ⟨[(k, .int)], rfl⟩ γ)) :=
      fun γ ↦ State.restrictEq_append_three _ γ
    have hgetx₁ : δ0.getVar hlx₁ = a := by
      dsimp only [δ0]
      rw [State.getVar_setVar_ne _ hly hlx₁ hyx₁,
        State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hx₁)),
        State.getVar_extend_left _ (Ctx.lookup_concat_self hx₁), State.getVar_extend_self _ hx₁]
    have hgetx₂ : δ0.getVar hlx₂ = b := by
      dsimp only [δ0]
      rw [State.getVar_setVar_ne _ hly hlx₂ hyx₂,
        State.getVar_extend_left _ (Ctx.lookup_concat_self hx₂), State.getVar_extend_self _ hx₂]
    have hgetk : δ0.getVar hlk = 0 := by
      dsimp only [δ0]
      rw [State.getVar_setVar_ne _ hly hlk hyk, State.getVar_extend_self _ hk]
    have hgety : δ0.getVar hly = 0 := State.getVar_setVar_self _ hly _
    have hrest_fin : ∀ (v : ℤ),
        State.restrictEq ⟨[(x₁, .int), (x₂, .int), (k, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩
          ((δ0.setVar hly v).setVar hlk b) = σ.setVar hy v := by
      intro v
      rw [hrest_eq, State.restrictEq_setVar_right (δ0.setVar hly v) hlk hk b]
      have hly₂ : Γ₂.lookup y = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
      have hly₁ : Γ₁.lookup y = some .int := Ctx.lookup_append_left hy
      rw [State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_left _ hly₁,
        State.restrictEq_setVar_left _ hy]
      dsimp only [δ0]
      rw [State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_left _ hly₁,
        State.restrictEq_setVar_left _ hy, State.restrictEq_extend, State.restrictEq_extend,
        State.restrictEq_extend, State.setVar_setVar_self]
    have hb_ev : evalTerm I (.binOp .intLe (.intLit 0) (.var x₂))
        (.binOp .intLe (.intLit 0) (.var hlx₂)) δ0 = PlotkinFlat.pure (intLeK 0 b) := by
      rw [evalTerm_intLe I (.intLit 0) (.var hlx₂) (evalTerm_intLit I 0 δ0)
        (evalTerm_var I hlx₂ δ0), hgetx₂]
    by_cases hb0 : 0 ≤ b
    · have hb_tt : evalTerm I (.binOp .intLe (.intLit 0) (.var x₂))
          (.binOp .intLe (.intLit 0) (.var hlx₂)) δ0 = PlotkinFlat.pure .tt := by
        simpa [intLeK_def, hb0] using hb_ev
      rw [evalCmd_ite_tt_pure I (.whileLoop hbNeg hsNeg) hb_tt
        (hpos_loop b.toNat δ0 (by rw [hgetx₂, hgetk, sub_zero, Int.toNat_of_nonneg hb0])),
        PlotkinFlat.ext_pure, State.restrictEq_refl, hgety, hgetx₁, hgetx₂, zero_add,
        Int.toNat_of_nonneg hb0, mul_comm, hrest_fin]
    · have hb_ff : evalTerm I (.binOp .intLe (.intLit 0) (.var x₂))
          (.binOp .intLe (.intLit 0) (.var hlx₂)) δ0 = PlotkinFlat.pure .ff := by
        simpa [intLeK_def, hb0] using hb_ev
      rw [evalCmd_ite_ff_pure I (.whileLoop hbPos hsPos) hb_ff
        (hneg_loop (-b).toNat δ0 (by rw [hgetx₂, hgetk, zero_sub, Int.toNat_of_nonneg (by omega)])),
        PlotkinFlat.ext_pure, State.restrictEq_refl, hgety, hgetx₁, hgetx₂, zero_sub,
        Int.toNat_of_nonneg (by omega), neg_mul, neg_neg, mul_comm, hrest_fin]
  have hwf_tail2 : CmdWellFormed Γ₂ (.seq (.letDecl k .int (.intLit 0))
      (.seq (.assign y (.intLit 0)) bodyIte)) Γ₃ :=
    .seq (.letDecl hk (.intLit 0)) (.seq (.assign (.intLit 0) hly) hbodyIte)
  have hwf_tail1 : CmdWellFormed Γ₁ (.seq (.letDecl x₂ .int m₂)
      (.seq (.letDecl k .int (.intLit 0)) (.seq (.assign y (.intLit 0)) bodyIte))) Γ₃ :=
    .seq (.letDecl hx₂ (hm₂.weaken (Δ := [(x₁, .int)]))) hwf_tail2
  have hwf_all : CmdWellFormed Γ (.seq (.letDecl x₁ .int m₁)
      (.seq (.letDecl x₂ .int m₂)
        (.seq (.letDecl k .int (.intLit 0)) (.seq (.assign y (.intLit 0)) bodyIte)))) Γ₃ :=
    .seq (.letDecl hx₁ hm₁) hwf_tail1
  change evalCmd I (Cmd.scope _) (intMulCmd_wellFormed hy hm₁ hm₂) σ = _
  rw [evalCmd_scope I hwf_all σ, evalCmd_seq I (.letDecl hx₁ hm₁) hwf_tail1 σ,
    evalCmd_letDecl I hx₁ hm₁ σ]
  have hext_assoc : ∀ {A B C : Type} (p : PlotkinFlat A) (f : A → PlotkinFlat B)
      (g : B → PlotkinFlat C),
      PlotkinFlat.ext g (PlotkinFlat.ext f p) =
        PlotkinFlat.ext (fun a ↦ PlotkinFlat.ext g (f a)) p := by
    intro A B C p f g; apply PlotkinFlat.ext_set; intro c
    cases c with
    | bot =>
      rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_ext_iff]
      simp only [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.bot_mem_ext_iff]
      constructor
      · rintro ((h | ⟨a, ha, hb⟩) | ⟨b, ⟨a, ha, hb⟩, hg⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, ha, Or.inl hb⟩
        · exact Or.inr ⟨a, ha, Or.inr ⟨b, hb, hg⟩⟩
      · rintro (h | ⟨a, ha, hb | ⟨b, hb, hg⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨a, ha, hb⟩)
        · exact Or.inr ⟨b, ⟨a, ha, hb⟩, hg⟩
    | val z =>
      rw [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.val_mem_ext_iff]
      simp only [PlotkinFlat.val_mem_ext_iff]
      exact ⟨fun ⟨b, ⟨a, ha, hb⟩, hz⟩ ↦ ⟨a, ha, b, hb, hz⟩,
        fun ⟨a, ha, b, hb, hz⟩ ↦ ⟨b, ⟨a, ha, hb⟩, hz⟩⟩
  rw [hext_assoc, hext_assoc]
  have hinner : ∀ a : ℤ,
      PlotkinFlat.ext
        (fun δ ↦ PlotkinFlat.pure (State.restrictEq hwf_all.exists_append δ))
        (evalCmd I _ hwf_tail1 (σ.extend x₁ a)) =
      PlotkinFlat.ext (fun b ↦ PlotkinFlat.pure (σ.setVar hy (a * b))) (evalTerm I m₂ hm₂ σ) := by
    intro a
    rw [evalCmd_seq I (.letDecl hx₂ (hm₂.weaken (Δ := [(x₁, .int)]))) hwf_tail2,
      evalCmd_letDecl I hx₂ (hm₂.weaken (Δ := [(x₁, .int)])), evalTerm_weaken_extend I hm₂,
      hext_assoc, hext_assoc]
    congr 1; funext b
    rw [PlotkinFlat.ext_pure,
      evalCmd_seq_pure I
        (evalCmd_letDecl_pure I hk (evalTerm_intLit I 0 ((σ.extend x₁ a).extend x₂ b))),
      evalCmd_seq_pure I (evalCmd_assign_pure I hly (evalTerm_intLit I 0 _))]
    exact hbody_eval a b
  have houter : PlotkinFlat.ext
      (fun a ↦ PlotkinFlat.ext (fun b ↦ PlotkinFlat.pure (σ.setVar hy (a * b)))
        (evalTerm I m₂ hm₂ σ))
      (evalTerm I m₁ hm₁ σ) =
      PlotkinFlat.extPair (fun a b ↦ PlotkinFlat.pure (σ.setVar hy (a * b)))
        (evalTerm I m₁ hm₁ σ) (evalTerm I m₂ hm₂ σ) := by
    apply PlotkinFlat.ext_set; intro c
    cases c with
    | bot =>
      rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_extPair_iff]
      simp only [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.mem_pure_iff, reduceCtorEq]
      constructor
      · rintro (h1 | ⟨a, ha, h2 | ⟨b, _, hb⟩⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact False.elim hb
      · rintro (h1 | h2 | ⟨_, _, _, _, h3⟩)
        · exact Or.inl h1
        · by_cases hm1b : Flat.bot ∈ evalTerm I m₁ hm₁ σ
          · exact Or.inl hm1b
          · obtain ⟨c, hc⟩ := (evalTerm I m₁ hm₁ σ).nonempty
            cases c with
            | bot => exact Or.inl hc
            | val a => exact Or.inr ⟨a, hc, Or.inl h2⟩
        · exact False.elim h3
    | val δ =>
      rw [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.val_mem_extPair_iff]
      simp only [PlotkinFlat.val_mem_ext_iff]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ha, hb, h⟩,
        fun ⟨a, b, ha, hb, h⟩ ↦ ⟨a, ha, b, hb, h⟩⟩
  rw [← houter]; congr 1; funext a; rw [PlotkinFlat.ext_pure]; exact hinner a

/-- Section 5.1.4 real-exponentiation command abbreviation `y :≡ u ^ m` (`lmcs_final.tex` lines
1585–1596) for `u : ℝ`, `m : ℤ`, `y : ℝ`. -/
def realPowCmd {sig : ExtSig} (Γ : Ctx) (y : Var) (u m : Term sig) : Cmd sig :=
  let base := freshVar Γ 0
  let exp := freshVar Γ 1
  let k := freshVar Γ 2
  Cmd.scope <|
    .seq (.letDecl base .real u) <|
    .seq (.letDecl exp .int m) <|
    .seq (.letDecl k .int (.intLit 0)) <|
    .seq (.assign y (Term.intReal 1)) <|
      .ite (.binOp .intLe (.intLit 0) (.var exp))
        (.whileLoop (.binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var exp))
          (.seq (.assign y (.binOp .realMul (.var y) (.var base)))
            (.assign k (.binOp .add (.var k) (.intLit 1)))))
        (.whileLoop (.binOp .intLe (.binOp .add (.var exp) (.intLit 1)) (.var k))
          (.seq (.assign y ((Term.var y).div (.var base)))
            (.assign k ((Term.var k).sub (.intLit 1)))))

theorem realPowCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {y : Var} {u m : Term sig}
    (hy : Γ.lookup y = some .real) (hu : HasType Γ u .real) (hm : HasType Γ m .int) :
    CmdWellFormed Γ (realPowCmd Γ y u m) Γ := by
  let base := freshVar Γ 0
  let exp := freshVar Γ 1
  let k := freshVar Γ 2
  let Γ₁ := Γ ++ [(base, .real)]
  let Γ₂ := Γ₁ ++ [(exp, .int)]
  let Γ₃ := Γ₂ ++ [(k, .int)]
  have hbase : base ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hexp : exp ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hk : k ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hly : Γ₃.lookup y = some .real :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
  have hlbase : Γ₃.lookup base = some .real :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hbase))
  have hlexp : Γ₃.lookup exp = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_concat_self hexp)
  have hlk : Γ₃.lookup k = some .int := Ctx.lookup_concat_self hk
  refine .ite (Γ₁ := Γ₃) (.kleeneLit .tt) ?_ (.skip Γ)
  refine .seq (.letDecl hbase hu) <|
    .seq (.letDecl hexp (hm.weaken (Δ := [(base, .real)]))) <|
    .seq (.letDecl hk (.intLit 0)) <|
    .seq (.assign (HasType.intReal Γ₃ 1) hly) <|
    .ite (Γ₁ := Γ₃) (Γ₂ := Γ₃) (.binOp .intLe (.intLit 0) (.var hlexp)) ?_ ?_
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlexp))
      (.seq (.assign (.binOp .realMul (.var hly) (.var hlbase)) hly)
        (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk))
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlexp) (.intLit 1)) (.var hlk))
      (.seq (.assign (HasType.div_real (.var hly) (.var hlbase)) hly)
        (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk))

/-- Deterministic semantic equation of `realPowCmd` (`y :≡ u ^ m` for `m ≥ 0` or `u ≠ 0`). -/
theorem evalCmd_realPowCmd_pure {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {y : Var}
    {u m : Term sig} (hy : Γ.lookup y = some .real)
    (hu : HasType Γ u .real) (hm : HasType Γ m .int) {σ : State Γ} {r : ℝ} {e : ℤ}
    (eu : evalTerm I u hu σ = PlotkinFlat.pure r)
    (em : evalTerm I m hm σ = PlotkinFlat.pure e) (hne : 0 ≤ e ∨ r ≠ 0) :
    evalCmd I (realPowCmd Γ y u m) (realPowCmd_wellFormed hy hu hm) σ =
      PlotkinFlat.pure (σ.setVar hy (r ^ e)) := by
  let base := freshVar Γ 0
  let exp := freshVar Γ 1
  let k := freshVar Γ 2
  let Γ₁ := Γ ++ [(base, .real)]
  let Γ₂ := Γ₁ ++ [(exp, .int)]
  let Γ₃ := Γ₂ ++ [(k, .int)]
  have hbase : base ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hexp : exp ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hk : k ∉ Γ₂.dom :=
    notMem_dom_concat (notMem_dom_concat (freshVar_notMem_dom Γ 2)
      (freshVar_ne_of_ne Γ (by decide))) (freshVar_ne_of_ne Γ (by decide))
  have hly : Γ₃.lookup y = some .real :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_append_left hy))
  have hlbase : Γ₃.lookup base = some .real :=
    Ctx.lookup_append_left (Ctx.lookup_append_left (Ctx.lookup_concat_self hbase))
  have hlexp : Γ₃.lookup exp = some .int :=
    Ctx.lookup_append_left (Ctx.lookup_concat_self hexp)
  have hlk : Γ₃.lookup k = some .int := Ctx.lookup_concat_self hk
  have hybase : y ≠ base := (freshVar_ne_of_lookup hy 0).symm
  have hyexp : y ≠ exp := (freshVar_ne_of_lookup hy 1).symm
  have hyk : y ≠ k := (freshVar_ne_of_lookup hy 2).symm
  have hbasek : base ≠ k := freshVar_ne_of_ne Γ (by decide)
  have hexpk : exp ≠ k := freshVar_ne_of_ne Γ (by decide)
  let bPos : Term sig := .binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var exp)
  let sPos : Cmd sig :=
    .seq (.assign y (.binOp .realMul (.var y) (.var base)))
      (.assign k (.binOp .add (.var k) (.intLit 1)))
  have hbPos : HasType Γ₃ bPos .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlexp)
  have hsPos : CmdWellFormed Γ₃ sPos Γ₃ :=
    .seq (.assign (.binOp .realMul (.var hly) (.var hlbase)) hly)
      (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk)
  have hpos_loop : ∀ (n : ℕ) (δ : State Γ₃),
      δ.getVar hlexp - δ.getVar hlk = (n : ℤ) →
      evalCmd I (.whileLoop bPos sPos) (.whileLoop hbPos hsPos) δ =
        PlotkinFlat.pure
          ((δ.setVar hly (δ.getVar hly * (δ.getVar hlbase) ^ n)).setVar hlk (δ.getVar hlexp)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd
      have hbff : evalTerm I bPos hbPos δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlexp)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlexp δ)]
        have hnot : ¬ (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlexp : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsPos hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlexp : ℤ) := by
        push_cast at hd; linarith
      simp only [pow_zero, mul_one, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd
      let δ₁ := (δ.setVar hly (δ.getVar hly * δ.getVar hlbase)).setVar hlk (δ.getVar hlk + 1)
      have hbtt : evalTerm I bPos hbPos δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlexp)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlexp δ)]
        have hle : (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlexp : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sPos hsPos δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hly
              (evalTerm_mul_real I (.var hly) (.var hlbase) (evalTerm_var I hly δ)
                (evalTerm_var I hlbase δ))),
          evalCmd_assign_pure I hlk
            (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [State.getVar_setVar_ne _ hly hlk hyk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hexp1 : δ₁.getVar hlexp = δ.getVar hlexp := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlexp hexpk.symm,
          State.getVar_setVar_ne _ hly hlexp hyexp]
      have hbase1 : δ₁.getVar hlbase = δ.getVar hlbase := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlbase hbasek.symm,
          State.getVar_setVar_ne _ hly hlbase hybase]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk + 1 := State.getVar_setVar_self _ hlk _
      have hy1 : δ₁.getVar hly = δ.getVar hly * δ.getVar hlbase := by
        rw [State.getVar_setVar_ne _ hlk hly hyk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hexp1, hk1]; push_cast at hd; linarith), hexp1, hbase1, hy1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hly hyk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 2; rw [pow_succ']; ring
  let bNeg : Term sig := .binOp .intLe (.binOp .add (.var exp) (.intLit 1)) (.var k)
  let sNeg : Cmd sig :=
    .seq (.assign y ((Term.var y).div (.var base)))
      (.assign k ((Term.var k).sub (.intLit 1)))
  have hbNeg : HasType Γ₃ bNeg .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlexp) (.intLit 1)) (.var hlk)
  have hsNeg : CmdWellFormed Γ₃ sNeg Γ₃ :=
    .seq (.assign (HasType.div_real (.var hly) (.var hlbase)) hly)
      (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk)
  have hneg_loop : ∀ (n : ℕ) (δ : State Γ₃),
      δ.getVar hlk - δ.getVar hlexp = (n : ℤ) → δ.getVar hlbase ≠ 0 →
      evalCmd I (.whileLoop bNeg sNeg) (.whileLoop hbNeg hsNeg) δ =
        PlotkinFlat.pure
          ((δ.setVar hly (δ.getVar hly * ((δ.getVar hlbase) ^ n)⁻¹)).setVar hlk
            (δ.getVar hlexp)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd _
      have hbff : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlexp) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlexp) (.intLit 1) (evalTerm_var I hlexp δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hnot : ¬ (δ.getVar hlexp : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsNeg hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlexp : ℤ) := by
        push_cast at hd; linarith
      simp only [pow_zero, inv_one, mul_one, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd hne0
      let δ₁ := (δ.setVar hly (δ.getVar hly / δ.getVar hlbase)).setVar hlk (δ.getVar hlk - 1)
      have hbtt : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlexp) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlexp) (.intLit 1) (evalTerm_var I hlexp δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hle : (δ.getVar hlexp : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sNeg hsNeg δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hly
              (evalTerm_div_real I (.var hly) (.var hlbase) (evalTerm_var I hly δ)
                (evalTerm_var I hlbase δ) hne0)),
          evalCmd_assign_pure I hlk
            (evalTerm_sub_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [State.getVar_setVar_ne _ hly hlk hyk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hexp1 : δ₁.getVar hlexp = δ.getVar hlexp := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlexp hexpk.symm,
          State.getVar_setVar_ne _ hly hlexp hyexp]
      have hbase1 : δ₁.getVar hlbase = δ.getVar hlbase := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlbase hbasek.symm,
          State.getVar_setVar_ne _ hly hlbase hybase]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk - 1 := State.getVar_setVar_self _ hlk _
      have hy1 : δ₁.getVar hly = δ.getVar hly / δ.getVar hlbase := by
        rw [State.getVar_setVar_ne _ hlk hly hyk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hexp1, hk1]; push_cast at hd; linarith) (hbase1 ▸ hne0), hexp1, hbase1, hy1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hly hyk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 1; rw [div_eq_mul_inv, pow_succ', mul_inv, mul_assoc]
  set δ0 : State Γ₃ := (((σ.extend base r).extend exp e).extend k (0 : ℤ)).setVar hly 1
  have hgetbase : δ0.getVar hlbase = r := by
    dsimp only [δ0]
    rw [State.getVar_setVar_ne _ hly hlbase hybase,
      State.getVar_extend_left _ (Ctx.lookup_append_left (Ctx.lookup_concat_self hbase)),
      State.getVar_extend_left _ (Ctx.lookup_concat_self hbase), State.getVar_extend_self _ hbase]
  have hgetexp : δ0.getVar hlexp = e := by
    dsimp only [δ0]
    rw [State.getVar_setVar_ne _ hly hlexp hyexp,
      State.getVar_extend_left _ (Ctx.lookup_concat_self hexp), State.getVar_extend_self _ hexp]
  have hgetk : δ0.getVar hlk = 0 := by
    dsimp only [δ0]
    rw [State.getVar_setVar_ne _ hly hlk hyk, State.getVar_extend_self _ hk]
  have hgety : δ0.getVar hly = 1 := State.getVar_setVar_self _ hly _
  have hrest_fin : ∀ (v : ℝ),
      State.restrictEq ⟨[(base, .real), (exp, .int), (k, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩
        ((δ0.setVar hly v).setVar hlk e) = σ.setVar hy v := by
    intro v
    have hrest_eq : ∀ (γ : State Γ₃),
        State.restrictEq ⟨[(base, .real), (exp, .int), (k, .int)], by simp [Γ₃, Γ₂, Γ₁]⟩ γ =
          State.restrictEq ⟨[(base, .real)], rfl⟩
            (State.restrictEq ⟨[(exp, .int)], rfl⟩ (State.restrictEq ⟨[(k, .int)], rfl⟩ γ)) :=
      fun γ ↦ State.restrictEq_append_three _ γ
    rw [hrest_eq, State.restrictEq_setVar_right (δ0.setVar hly v) hlk hk e]
    have hly₂ : Γ₂.lookup y = some .real := Ctx.lookup_append_left (Ctx.lookup_append_left hy)
    have hly₁ : Γ₁.lookup y = some .real := Ctx.lookup_append_left hy
    rw [State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_left _ hly₁,
      State.restrictEq_setVar_left _ hy]
    dsimp only [δ0]
    rw [State.restrictEq_setVar_left _ hly₂, State.restrictEq_setVar_left _ hly₁,
      State.restrictEq_setVar_left _ hy, State.restrictEq_extend, State.restrictEq_extend,
      State.restrictEq_extend, State.setVar_setVar_self]
  have hwf_inner : CmdWellFormed Γ (.seq (.letDecl base .real u) (.seq (.letDecl exp .int m)
      (.seq (.letDecl k .int (.intLit 0)) (.seq (.assign y (Term.intReal 1))
        (.ite (.binOp .intLe (.intLit 0) (.var exp))
          (.whileLoop bPos sPos) (.whileLoop bNeg sNeg)))))) Γ₃ :=
    .seq (.letDecl hbase hu) <| .seq (.letDecl hexp (hm.weaken (Δ := [(base, .real)]))) <|
      .seq (.letDecl hk (.intLit 0)) <| .seq (.assign (HasType.intReal Γ₃ 1) hly) <|
        .ite (.binOp .intLe (.intLit 0) (.var hlexp)) (.whileLoop hbPos hsPos)
          (.whileLoop hbNeg hsNeg)
  have hinner_eval : evalCmd I _ hwf_inner σ =
      PlotkinFlat.pure ((δ0.setVar hly (r ^ e)).setVar hlk e) := by
    have em1 : evalTerm I m (hm.weaken (Δ := [(base, .real)])) (σ.extend base r) =
        PlotkinFlat.pure e := by rw [evalTerm_weaken_extend I hm, em]
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hbase eu),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hexp em1),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hk (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_assign_pure I hly (evalTerm_intReal I 1 _))]
    have hcast1 : ((1 : ℤ) : ℝ) = 1 := Int.cast_one
    rw [hcast1]
    have hb_ev : evalTerm I (.binOp .intLe (.intLit 0) (.var exp))
        (.binOp .intLe (.intLit 0) (.var hlexp)) δ0 = PlotkinFlat.pure (intLeK 0 e) := by
      rw [evalTerm_intLe I (.intLit 0) (.var hlexp) (evalTerm_intLit I 0 δ0)
        (evalTerm_var I hlexp δ0), hgetexp]
    by_cases he0 : 0 ≤ e
    · have hb_tt : evalTerm I (.binOp .intLe (.intLit 0) (.var exp))
          (.binOp .intLe (.intLit 0) (.var hlexp)) δ0 = PlotkinFlat.pure .tt := by
        simpa [intLeK_def, he0] using hb_ev
      rw [evalCmd_ite_tt_pure I (.whileLoop hbNeg hsNeg) hb_tt
        (hpos_loop e.toNat δ0 (by rw [hgetexp, hgetk, sub_zero, Int.toNat_of_nonneg he0])),
        State.restrictEq_refl, hgety, hgetbase, hgetexp, one_mul]
      have : r ^ e.toNat = r ^ e := by rw [← zpow_natCast, Int.toNat_of_nonneg he0]
      rw [this]
    · have hb_ff : evalTerm I (.binOp .intLe (.intLit 0) (.var exp))
          (.binOp .intLe (.intLit 0) (.var hlexp)) δ0 = PlotkinFlat.pure .ff := by
        simpa [intLeK_def, he0] using hb_ev
      have hr0 : r ≠ 0 := hne.resolve_left he0
      rw [evalCmd_ite_ff_pure I (.whileLoop hbPos hsPos) hb_ff
        (hneg_loop (-e).toNat δ0
          (by rw [hgetexp, hgetk, zero_sub, Int.toNat_of_nonneg (by omega)])
          (hgetbase ▸ hr0)),
        State.restrictEq_refl, hgety, hgetbase, hgetexp, one_mul]
      have : (r ^ (-e).toNat)⁻¹ = r ^ e := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, neg_neg]
      rw [this]
  exact (evalCmd_scope_pure I (h := realPowCmd_wellFormed hy hu hm) hinner_eval).trans
    (by rw [hrest_fin])

/-- Section 5.3 integer-to-real coercion command `x :≡ real(z)` (`lmcs_final.tex` lines
2136–2146). -/
def intToRealCmd {sig : ExtSig} (Γ : Ctx) (x z : Var) : Cmd sig :=
  let zv := freshVar Γ 0
  let k := freshVar Γ 1
  Cmd.scope <|
    .seq (.letDecl zv .int (.var z)) <|
    .seq (.letDecl k .int (.intLit 0)) <|
    .seq (.assign x (Term.intReal 0)) <|
      .ite (.binOp .intLe (.intLit 0) (.var zv))
        (.whileLoop (.binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var zv))
          (.seq (.assign x (.binOp .add (.var x) (Term.intReal 1)))
            (.assign k (.binOp .add (.var k) (.intLit 1)))))
        (.whileLoop (.binOp .intLe (.binOp .add (.var zv) (.intLit 1)) (.var k))
          (.seq (.assign x ((Term.var x).sub (Term.intReal 1)))
            (.assign k ((Term.var k).sub (.intLit 1)))))

theorem intToRealCmd_wellFormed {sig : ExtSig} {Γ : Ctx} {x z : Var}
    (hx : Γ.lookup x = some .real) (hz : Γ.lookup z = some .int) :
    CmdWellFormed Γ (intToRealCmd (sig := sig) Γ x z) Γ := by
  let zv := freshVar Γ 0
  let k := freshVar Γ 1
  let Γ₁ := Γ ++ [(zv, .int)]
  let Γ₂ := Γ₁ ++ [(k, .int)]
  have hzv : zv ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hk : k ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hlx : Γ₂.lookup x = some .real := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
  have hlzv : Γ₂.lookup zv = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hzv)
  have hlk : Γ₂.lookup k = some .int := Ctx.lookup_concat_self hk
  refine .ite (Γ₁ := Γ₂) (.kleeneLit .tt) ?_ (.skip Γ)
  refine .seq (.letDecl hzv (.var hz)) <|
    .seq (.letDecl hk (.intLit 0)) <|
    .seq (.assign (HasType.intReal Γ₂ 0) hlx) <|
    .ite (Γ₁ := Γ₂) (Γ₂ := Γ₂) (.binOp .intLe (.intLit 0) (.var hlzv)) ?_ ?_
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlzv))
      (.seq (.assign (.binOp .addReal (.var hlx) (HasType.intReal Γ₂ 1)) hlx)
        (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk))
  · exact .whileLoop (.binOp .intLe (.binOp .addInt (.var hlzv) (.intLit 1)) (.var hlk))
      (.seq (.assign (HasType.sub_real (.var hlx) (HasType.intReal Γ₂ 1)) hlx)
        (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk))

/-- Exact semantic equation of `intToRealCmd` (`lmcs_final.tex` lines 2144–2146):
`⟦x :≡ real(z)⟧ σ = {σ[x ↦ (σ(z) : ℝ)]}`. -/
theorem evalCmd_intToRealCmd {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx} {x z : Var}
    (hx : Γ.lookup x = some .real) (hz : Γ.lookup z = some .int) (σ : State Γ) :
    evalCmd I (intToRealCmd Γ x z) (intToRealCmd_wellFormed hx hz) σ =
      PlotkinFlat.pure (σ.setVar hx (σ.getVar hz : ℝ)) := by
  let zv := freshVar Γ 0
  let k := freshVar Γ 1
  let Γ₁ := Γ ++ [(zv, .int)]
  let Γ₂ := Γ₁ ++ [(k, .int)]
  have hzv : zv ∉ Γ.dom := freshVar_notMem_dom Γ 0
  have hk : k ∉ Γ₁.dom :=
    notMem_dom_concat (freshVar_notMem_dom Γ 1) (freshVar_ne_of_ne Γ (by decide))
  have hlx : Γ₂.lookup x = some .real := Ctx.lookup_append_left (Ctx.lookup_append_left hx)
  have hlzv : Γ₂.lookup zv = some .int := Ctx.lookup_append_left (Ctx.lookup_concat_self hzv)
  have hlk : Γ₂.lookup k = some .int := Ctx.lookup_concat_self hk
  have hxzv : x ≠ zv := (freshVar_ne_of_lookup hx 0).symm
  have hxk : x ≠ k := (freshVar_ne_of_lookup hx 1).symm
  have hzvk : zv ≠ k := freshVar_ne_of_ne Γ (by decide)
  let bPos : Term sig := .binOp .intLe (.binOp .add (.var k) (.intLit 1)) (.var zv)
  let sPos : Cmd sig :=
    .seq (.assign x (.binOp .add (.var x) (Term.intReal 1)))
      (.assign k (.binOp .add (.var k) (.intLit 1)))
  have hbPos : HasType Γ₂ bPos .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlzv)
  have hsPos : CmdWellFormed Γ₂ sPos Γ₂ :=
    .seq (.assign (.binOp .addReal (.var hlx) (HasType.intReal Γ₂ 1)) hlx)
      (.assign (.binOp .addInt (.var hlk) (.intLit 1)) hlk)
  have hpos_loop : ∀ (n : ℕ) (δ : State Γ₂),
      δ.getVar hlzv - δ.getVar hlk = (n : ℤ) →
      evalCmd I (.whileLoop bPos sPos) (.whileLoop hbPos hsPos) δ =
        PlotkinFlat.pure
          ((δ.setVar hlx (δ.getVar hlx + (n : ℝ))).setVar hlk (δ.getVar hlzv)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd
      have hbff : evalTerm I bPos hbPos δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlzv)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlzv δ)]
        have hnot : ¬ (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlzv : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsPos hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlzv : ℤ) := by
        push_cast at hd; linarith
      simp only [Nat.cast_zero, add_zero, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd
      let δ₁ := (δ.setVar hlx (δ.getVar hlx + 1)).setVar hlk (δ.getVar hlk + 1)
      have hbtt : evalTerm I bPos hbPos δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlk) (.intLit 1)) (.var hlzv)
          (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk δ) (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlzv δ)]
        have hle : (δ.getVar hlk : ℤ) + 1 ≤ (δ.getVar hlzv : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sPos hsPos δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlx
              (evalTerm_add_real I (.var hlx) (HasType.intReal Γ₂ 1) (evalTerm_var I hlx δ)
                (evalTerm_intReal I 1 δ))),
          evalCmd_assign_pure I hlk
            (evalTerm_add_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [Int.cast_one, State.getVar_setVar_ne _ hlx hlk hxk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hzv1 : δ₁.getVar hlzv = δ.getVar hlzv := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlzv hzvk.symm,
          State.getVar_setVar_ne _ hlx hlzv hxzv]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk + 1 := State.getVar_setVar_self _ hlk _
      have hx1 : δ₁.getVar hlx = δ.getVar hlx + 1 := by
        rw [State.getVar_setVar_ne _ hlk hlx hxk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hzv1, hk1]; push_cast at hd; linarith), hzv1, hx1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hlx hxk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 2; push_cast; ring
  let bNeg : Term sig := .binOp .intLe (.binOp .add (.var zv) (.intLit 1)) (.var k)
  let sNeg : Cmd sig :=
    .seq (.assign x ((Term.var x).sub (Term.intReal 1)))
      (.assign k ((Term.var k).sub (.intLit 1)))
  have hbNeg : HasType Γ₂ bNeg .kleene :=
    .binOp .intLe (.binOp .addInt (.var hlzv) (.intLit 1)) (.var hlk)
  have hsNeg : CmdWellFormed Γ₂ sNeg Γ₂ :=
    .seq (.assign (HasType.sub_real (.var hlx) (HasType.intReal Γ₂ 1)) hlx)
      (.assign (HasType.sub_int (.var hlk) (.intLit 1)) hlk)
  have hneg_loop : ∀ (n : ℕ) (δ : State Γ₂),
      δ.getVar hlk - δ.getVar hlzv = (n : ℤ) →
      evalCmd I (.whileLoop bNeg sNeg) (.whileLoop hbNeg hsNeg) δ =
        PlotkinFlat.pure
          ((δ.setVar hlx (δ.getVar hlx - (n : ℝ))).setVar hlk (δ.getVar hlzv)) := by
    intro n
    induction n with
    | zero =>
      intro δ hd
      have hbff : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .ff := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlzv) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlzv) (.intLit 1) (evalTerm_var I hlzv δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hnot : ¬ (δ.getVar hlzv : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          push_cast at hd; linarith
        simp [intLeK_def, hnot]
      rw [evalCmd_whileLoop_ff I hsNeg hbff]
      have hkeq : (δ.getVar hlk : ℤ) = (δ.getVar hlzv : ℤ) := by
        push_cast at hd; linarith
      simp only [Nat.cast_zero, sub_zero, State.setVar_eq_self, ← hkeq]
    | succ n ih =>
      intro δ hd
      let δ₁ := (δ.setVar hlx (δ.getVar hlx - 1)).setVar hlk (δ.getVar hlk - 1)
      have hbtt : evalTerm I bNeg hbNeg δ = PlotkinFlat.pure .tt := by
        rw [evalTerm_intLe I (.binOp .addInt (.var hlzv) (.intLit 1)) (.var hlk)
          (evalTerm_add_int I (.var hlzv) (.intLit 1) (evalTerm_var I hlzv δ)
            (evalTerm_intLit I 1 δ))
          (evalTerm_var I hlk δ)]
        have hle : (δ.getVar hlzv : ℤ) + 1 ≤ (δ.getVar hlk : ℤ) := by
          have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n; push_cast at hd; linarith
        simp [intLeK_def, hle]
      have hstep : evalCmd I sNeg hsNeg δ = PlotkinFlat.pure δ₁ := by
        rw [evalCmd_seq_pure I (evalCmd_assign_pure I hlx
              (evalTerm_sub_real I (.var hlx) (HasType.intReal Γ₂ 1) (evalTerm_var I hlx δ)
                (evalTerm_intReal I 1 δ))),
          evalCmd_assign_pure I hlk
            (evalTerm_sub_int I (.var hlk) (.intLit 1) (evalTerm_var I hlk _)
              (evalTerm_intLit I 1 _))]
        simp only [Int.cast_one, State.getVar_setVar_ne _ hlx hlk hxk, δ₁]
      rw [evalCmd_whileLoop_tt I hbtt hstep, State.restrictEq_refl]
      have hzv1 : δ₁.getVar hlzv = δ.getVar hlzv := by
        simp only [δ₁, State.getVar_setVar_ne _ hlk hlzv hzvk.symm,
          State.getVar_setVar_ne _ hlx hlzv hxzv]
      have hk1 : δ₁.getVar hlk = δ.getVar hlk - 1 := State.getVar_setVar_self _ hlk _
      have hx1 : δ₁.getVar hlx = δ.getVar hlx - 1 := by
        rw [State.getVar_setVar_ne _ hlk hlx hxk.symm, State.getVar_setVar_self]
      rw [ih δ₁ (by rw [hzv1, hk1]; push_cast at hd; linarith), hzv1, hx1]
      congr 1
      rw [State.setVar_setVar_comm _ hlk hlx hxk.symm, State.setVar_setVar_self,
        State.setVar_setVar_self]
      congr 2; push_cast; ring
  set zval : ℤ := σ.getVar hz
  set δ0 : State Γ₂ := ((σ.extend zv zval).extend k (0 : ℤ)).setVar hlx 0
  have hgetzv : δ0.getVar hlzv = zval := by
    dsimp only [δ0]
    rw [State.getVar_setVar_ne _ hlx hlzv hxzv,
      State.getVar_extend_left _ (Ctx.lookup_concat_self hzv), State.getVar_extend_self _ hzv]
  have hgetk : δ0.getVar hlk = 0 := by
    dsimp only [δ0]
    rw [State.getVar_setVar_ne _ hlx hlk hxk, State.getVar_extend_self _ hk]
  have hgetx : δ0.getVar hlx = 0 := State.getVar_setVar_self _ hlx _
  have hrest_fin : ∀ (v : ℝ),
      State.restrictEq ⟨[(zv, .int), (k, .int)], by simp [Γ₂, Γ₁]⟩
        ((δ0.setVar hlx v).setVar hlk zval) = σ.setVar hx v := by
    intro v
    have hrest_eq : ∀ (γ : State Γ₂),
        State.restrictEq ⟨[(zv, .int), (k, .int)], by simp [Γ₂, Γ₁]⟩ γ =
          State.restrictEq ⟨[(zv, .int)], rfl⟩ (State.restrictEq ⟨[(k, .int)], rfl⟩ γ) :=
      fun γ ↦ State.restrictEq_append_two _ γ
    rw [hrest_eq, State.restrictEq_setVar_right (δ0.setVar hlx v) hlk hk zval]
    have hlx₁ : Γ₁.lookup x = some .real := Ctx.lookup_append_left hx
    rw [State.restrictEq_setVar_left _ hlx₁, State.restrictEq_setVar_left _ hx]
    dsimp only [δ0]
    rw [State.restrictEq_setVar_left _ hlx₁, State.restrictEq_setVar_left _ hx,
      State.restrictEq_extend, State.restrictEq_extend, State.setVar_setVar_self]
  have hwf_inner : CmdWellFormed Γ (.seq (.letDecl zv .int (.var z))
      (.seq (.letDecl k .int (.intLit 0)) (.seq (.assign x (Term.intReal 0))
        (.ite (.binOp .intLe (.intLit 0) (.var zv))
          (.whileLoop bPos sPos) (.whileLoop bNeg sNeg))))) Γ₂ :=
    .seq (.letDecl hzv (.var hz)) <| .seq (.letDecl hk (.intLit 0)) <|
      .seq (.assign (HasType.intReal Γ₂ 0) hlx) <|
        .ite (.binOp .intLe (.intLit 0) (.var hlzv)) (.whileLoop hbPos hsPos)
          (.whileLoop hbNeg hsNeg)
  have hinner_eval : evalCmd I _ hwf_inner σ =
      PlotkinFlat.pure ((δ0.setVar hlx (zval : ℝ)).setVar hlk zval) := by
    rw [evalCmd_seq_pure I (evalCmd_letDecl_pure I hzv (evalTerm_var I hz σ)),
      evalCmd_seq_pure I (evalCmd_letDecl_pure I hk (evalTerm_intLit I 0 _)),
      evalCmd_seq_pure I (evalCmd_assign_pure I hlx (evalTerm_intReal I 0 _))]
    have hcast0 : ((0 : ℤ) : ℝ) = 0 := Int.cast_zero
    rw [hcast0]
    have hb_ev : evalTerm I (.binOp .intLe (.intLit 0) (.var zv))
        (.binOp .intLe (.intLit 0) (.var hlzv)) δ0 = PlotkinFlat.pure (intLeK 0 zval) := by
      rw [evalTerm_intLe I (.intLit 0) (.var hlzv) (evalTerm_intLit I 0 δ0)
        (evalTerm_var I hlzv δ0), hgetzv]
    by_cases hz0 : 0 ≤ zval
    · have hb_tt : evalTerm I (.binOp .intLe (.intLit 0) (.var zv))
          (.binOp .intLe (.intLit 0) (.var hlzv)) δ0 = PlotkinFlat.pure .tt := by
        simpa [intLeK_def, hz0] using hb_ev
      rw [evalCmd_ite_tt_pure I (.whileLoop hbNeg hsNeg) hb_tt
        (hpos_loop zval.toNat δ0 (by rw [hgetzv, hgetk, sub_zero, Int.toNat_of_nonneg hz0])),
        State.restrictEq_refl, hgetx, hgetzv, zero_add]
      have : ((zval.toNat : ℕ) : ℝ) = (zval : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
      rw [this]
    · have hb_ff : evalTerm I (.binOp .intLe (.intLit 0) (.var zv))
          (.binOp .intLe (.intLit 0) (.var hlzv)) δ0 = PlotkinFlat.pure .ff := by
        simpa [intLeK_def, hz0] using hb_ev
      rw [evalCmd_ite_ff_pure I (.whileLoop hbPos hsPos) hb_ff
        (hneg_loop (-zval).toNat δ0
          (by rw [hgetzv, hgetk, zero_sub, Int.toNat_of_nonneg (by omega)])),
        State.restrictEq_refl, hgetx, hgetzv, zero_sub]
      have : -(((-zval).toNat : ℕ) : ℝ) = (zval : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg, neg_neg]
      rw [this]
  exact (evalCmd_scope_pure I (h := intToRealCmd_wellFormed hx hz) hinner_eval).trans
    (by rw [hrest_fin])

end Papers.arxiv_1608_05787
