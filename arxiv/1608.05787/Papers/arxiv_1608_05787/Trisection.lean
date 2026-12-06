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

public import Papers.arxiv_1608_05787.HoareLogic
public import Papers.arxiv_1608_05787.ExamplePrograms

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Verification of Trisection in `ERC({f}, ∅)` (`Section 7`, Algorithm 9)

Formalizes Section 7 of `arXiv:1608.05787v10` (`lmcs_final.tex` lines 2942–3050):

- Continuous unique-root isolation predicate `uniq f a b` on an arbitrary interval `[a, b]`,
  generalized Intermediate Value Theorem (`g_IVT`), sub-interval refinement (`uniq_refinement`),
  and trisection sign-change dichotomy (`trisection_sign_dichotomy`).
- Algorithm 9 (`Trisection`) as a concrete `ERC({f}, ∅)` command `trisectionCmd` and real program
  `trisectionProg : RealProgram ExtSig.ofUnaryReal`.
- Syntactic specification formulas `contFormula`, `uniqFormula`, `trisectionInv`, `trisectionPost`,
  variant `trisectionV = b - a - 2^{p-1}`, and lower bound `trisectionL = 2^{p-3}` (tightening the
  source text's `2^{p-2}` so `(1/3)(b - a) > (4/3) 2^{p-3} > 2^{p-3}` whenever `b - a > 2^{p-1}`).
- Complete syntactic Hoare-logic derivation `trisection_hoare_deriv` (`HoareDeriv`) using the
  Figure 3 inference rules, validity `trisection_hoare_valid` via `hoare_sound` (**Theorem 6.11**),
  realizability `trisection_realizes_root` of unique continuous roots on arbitrary `[a, b]`, and a
  concrete witness `trisection_sqrt_ten_witness` computing `√10` for `f(x) = x^2 - 10` on `[2, 4]`.
-/

@[expose] public section

namespace Papers.arxiv_1608_05787

/-! ### 1. Continuous Unique-Root Isolation and Trisection Dichotomy -/

section TrisectionMath

/-- Unique root isolation predicate `uniq(f, a, b)` from `lmcs_final.tex` line 2971: `f` is
continuous on `[a, b]`, changes sign across `a` and `b`, and has a unique root in `(a, b)`. -/
def uniq (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ContinuousOn f (Set.Icc a b) ∧ f a * f b < 0 ∧ ∃! z : ℝ, a < z ∧ z < b ∧ f z = 0

/-- Strict Intermediate Value Theorem: if `f` is continuous on `[x, y]`, `x < y`, and
`f x * f y < 0`, then `f` has a root strictly inside `(x, y)`. -/
theorem g_IVT {f : ℝ → ℝ} {x y : ℝ} (hf : ContinuousOn f (Set.Icc x y))
    (hxy : x < y) (hsign : f x * f y < 0) :
    ∃ z : ℝ, x < z ∧ z < y ∧ f z = 0 := by
  have hfx_ne : f x ≠ 0 := left_ne_zero_of_mul (ne_of_lt hsign)
  have hfy_ne : f y ≠ 0 := right_ne_zero_of_mul (ne_of_lt hsign)
  have hmem_z : ∃ z ∈ Set.Icc x y, f z = 0 := by
    rcases lt_or_gt_of_ne hfx_ne with hfx_neg | hfx_pos
    · have hfy_pos : 0 < f y := by nlinarith
      exact intermediate_value_Icc hxy.le hf ⟨hfx_neg.le, hfy_pos.le⟩
    · have hfy_neg : f y < 0 := by nlinarith
      exact intermediate_value_Icc' hxy.le hf ⟨hfy_neg.le, hfx_pos.le⟩
  obtain ⟨z, ⟨hxz, hzy⟩, hfz⟩ := hmem_z
  have hxz' : x < z := lt_of_le_of_ne hxz fun h ↦ hfx_ne (h ▸ hfz)
  have hzy' : z < y := lt_of_le_of_ne hzy fun h ↦ hfy_ne (h.symm ▸ hfz)
  exact ⟨z, hxz', hzy', hfz⟩

theorem uniq_lt {f : ℝ → ℝ} {a b : ℝ} (h : uniq f a b) : a < b := by
  obtain ⟨_, _, z, ⟨haz, hzb, _⟩, _⟩ := h
  exact lt_trans haz hzb

/-- Sub-interval unique-root refinement (`lmcs_final.tex` lines 3028–3035). -/
theorem uniq_refinement {f : ℝ → ℝ} {a b x y : ℝ} (huniq : uniq f a b)
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) (hsign : f x * f y < 0) :
    uniq f x y := by
  obtain ⟨hf, _, z₀, ⟨haz₀, hz₀b, hfz₀⟩, hz₀_uniq⟩ := huniq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := fun t ht ↦ ⟨hax.trans ht.1, ht.2.trans hyb⟩
  have hf' : ContinuousOn f (Set.Icc x y) := hf.mono hsub
  obtain ⟨z₁, hxz₁, hz₁y, hfz₁⟩ := g_IVT hf' hxy hsign
  refine ⟨hf', hsign, z₁, ⟨hxz₁, hz₁y, hfz₁⟩, fun z ⟨hxz, hzy, hfz⟩ ↦ ?_⟩
  have hz_eq : z = z₀ := hz₀_uniq z ⟨lt_of_le_of_lt hax hxz, lt_of_lt_of_le hzy hyb, hfz⟩
  have hz₁_eq : z₁ = z₀ := hz₀_uniq z₁ ⟨lt_of_le_of_lt hax hxz₁, lt_of_lt_of_le hz₁y hyb, hfz₁⟩
  exact hz_eq.trans hz₁_eq.symm

private lemma two_roots_contradict_uniq {f : ℝ → ℝ} {a b u w : ℝ}
    (huniq : uniq f a b) (hau : a < u) (hub : u < b) (hfu : f u = 0)
    (haw : a < w) (hwb : w < b) (hfw : f w = 0) (huw : u ≠ w) : False := by
  obtain ⟨_, _, z₀, _, hz₀_uniq⟩ := huniq
  exact huw ((hz₀_uniq u ⟨hau, hub, hfu⟩).trans (hz₀_uniq w ⟨haw, hwb, hfw⟩).symm)

private lemma trisection_sign_aux {f : ℝ → ℝ} {a b : ℝ} (huniq : uniq f a b)
    (hfa_neg : f a < 0) (hfb_pos : 0 < f b)
    (h1 : 0 ≤ f (b / 3 + 2 * a / 3) * f b)
    (h2 : 0 ≤ f a * f (2 * b / 3 + a / 3)) : False := by
  have hab : a < b := uniq_lt huniq
  have hf : ContinuousOn f (Set.Icc a b) := huniq.1
  set m₁ : ℝ := b / 3 + 2 * a / 3
  set m₂ : ℝ := 2 * b / 3 + a / 3
  have ham₁ : a < m₁ := by dsimp only [m₁]; linarith
  have hm₁m₂ : m₁ < m₂ := by dsimp only [m₁, m₂]; linarith
  have hm₂b : m₂ < b := by dsimp only [m₂]; linarith
  have hfm₁_nn : 0 ≤ f m₁ := nonneg_of_mul_nonneg_left h1 hfb_pos
  have hfm₂_np : f m₂ ≤ 0 := nonpos_of_mul_nonneg_right h2 hfa_neg
  have hf_am₁ : ContinuousOn f (Set.Icc a m₁) := hf.mono fun t ht ↦ ⟨ht.1, ht.2.trans (by linarith)⟩
  have hf_m₁m₂ : ContinuousOn f (Set.Icc m₁ m₂) :=
    hf.mono fun t ht ↦ ⟨(by linarith : a ≤ m₁).trans ht.1, ht.2.trans (by linarith)⟩
  have hf_m₂b : ContinuousOn f (Set.Icc m₂ b) :=
    hf.mono fun t ht ↦ ⟨(by linarith : a ≤ m₂).trans ht.1, ht.2⟩
  rcases eq_or_lt_of_le hfm₁_nn with hfm₁_0 | hfm₁_pos
  · rcases eq_or_lt_of_le hfm₂_np with hfm₂_0 | hfm₂_neg
    · exact two_roots_contradict_uniq huniq ham₁ (hm₁m₂.trans hm₂b) hfm₁_0.symm
        (ham₁.trans hm₁m₂) hm₂b hfm₂_0 (ne_of_lt hm₁m₂)
    · obtain ⟨w, hmw, hwb, hfw⟩ := g_IVT hf_m₂b hm₂b (mul_neg_of_neg_of_pos hfm₂_neg hfb_pos)
      exact two_roots_contradict_uniq huniq ham₁ (hm₁m₂.trans hm₂b) hfm₁_0.symm
        ((ham₁.trans hm₁m₂).trans hmw) hwb hfw (ne_of_lt (hm₁m₂.trans hmw))
  · rcases eq_or_lt_of_le hfm₂_np with hfm₂_0 | hfm₂_neg
    · obtain ⟨u, hau, hum, hfu⟩ := g_IVT hf_am₁ ham₁ (mul_neg_of_neg_of_pos hfa_neg hfm₁_pos)
      exact two_roots_contradict_uniq huniq hau (hum.trans (hm₁m₂.trans hm₂b)) hfu
        (ham₁.trans hm₁m₂) hm₂b hfm₂_0 (ne_of_lt (hum.trans hm₁m₂))
    · obtain ⟨u, hau, hum, hfu⟩ := g_IVT hf_am₁ ham₁ (mul_neg_of_neg_of_pos hfa_neg hfm₁_pos)
      obtain ⟨w, hmw, hwm, hfw⟩ := g_IVT hf_m₁m₂ hm₁m₂ (mul_neg_of_pos_of_neg hfm₁_pos hfm₂_neg)
      exact two_roots_contradict_uniq huniq hau (hum.trans (hm₁m₂.trans hm₂b)) hfu
        (ham₁.trans hmw) (hwm.trans hm₂b) hfw (ne_of_lt (hum.trans hmw))

/-- Under `uniq f a b`, at least one of the two overlapping trisection subintervals exhibits a
strict sign change (`lmcs_final.tex` lines 2989–2990, 3037–3041). -/
theorem trisection_sign_dichotomy {f : ℝ → ℝ} {a b : ℝ} (huniq : uniq f a b) :
    f (b / 3 + 2 * a / 3) * f b < 0 ∨ f a * f (2 * b / 3 + a / 3) < 0 := by
  by_contra hneither
  push Not at hneither
  obtain ⟨h1, h2⟩ := hneither
  have hfab : f a * f b < 0 := huniq.2.1
  have hfa_ne : f a ≠ 0 := left_ne_zero_of_mul (ne_of_lt hfab)
  rcases lt_or_gt_of_ne hfa_ne with hfa_neg | hfa_pos
  · exact trisection_sign_aux huniq hfa_neg (by nlinarith) h1 h2
  · have huniq_neg : uniq (-f) a b := by
      obtain ⟨hf, _, z₀, ⟨haz₀, hz₀b, hfz₀⟩, hz₀_uniq⟩ := huniq
      refine ⟨hf.neg, by simp [hfab], z₀, ⟨haz₀, hz₀b, by simp [hfz₀]⟩, fun z ⟨hz1, hz2, hfz⟩ ↦
        hz₀_uniq z ⟨hz1, hz2, neg_eq_zero.mp (by simpa using hfz)⟩⟩
    exact trisection_sign_aux huniq_neg (by simp; linarith) (by simp; nlinarith)
      (by simp [h1]) (by simp [h2])

end TrisectionMath

/-! ### 2. Algorithm 9 (`Trisection`) in `ERC({f}, ∅)` (`lmcs_final.tex` lines 2952–2964) -/

section TrisectionProgram

/-- Interpretation of `ERC({f}, ∅)` for a total function `f : ℝ → ℝ`. -/
def trisectionInterp (f : ℝ → ℝ) : ExtInterp ExtSig.ofUnaryReal :=
  ExtInterp.ofUnaryReal fun x ↦ .val (f x)

/-- Real literal `3` in `ERC({f}, ∅)`. -/
def trisectionThree : Term ExtSig.ofUnaryReal := Term.natReal 3

/-- Real literal `2` in `ERC({f}, ∅)`. -/
def trisectionTwo : Term ExtSig.ofUnaryReal := Term.natReal 2

/-- Real literal `0` in `ERC({f}, ∅)`. -/
def trisectionZero : Term ExtSig.ofUnaryReal := Term.natReal 0

/-- Guard test `t̃₁ :≡ b - a < 2^p` (`lmcs_final.tex` line 2955). -/
def trisectionTilde1 : Term ExtSig.ofUnaryReal :=
  .binOp .realLt ((Term.var 2).sub (.var 1)) (.unOp .prec (.var 0))

/-- Guard test `t̃₂ :≡ 2^{p-1} < b - a` (`lmcs_final.tex` line 2955). -/
def trisectionTilde2 : Term ExtSig.ofUnaryReal :=
  .binOp .realLt (.unOp .prec ((Term.var 0).sub (.intLit 1))) ((Term.var 2).sub (.var 1))

/-- Right trisection point `b/3 + 2*a/3` (`lmcs_final.tex` line 2956). -/
def trisectionMidRight : Term ExtSig.ofUnaryReal :=
  .binOp .add ((Term.var 2).div trisectionThree)
    ((Term.binOp .realMul trisectionTwo (.var 1)).div trisectionThree)

/-- Left trisection point `2*b/3 + a/3` (`lmcs_final.tex` line 2956). -/
def trisectionMidLeft : Term ExtSig.ofUnaryReal :=
  .binOp .add ((Term.binOp .realMul trisectionTwo (.var 2)).div trisectionThree)
    ((Term.var 1).div trisectionThree)

/-- Sign-change test `t₁ :≡ f(b/3 + 2*a/3) * f(b) < 0` (`lmcs_final.tex` line 2956). -/
def trisectionTest1 : Term ExtSig.ofUnaryReal :=
  .binOp .realLt
    (.binOp .realMul (.callF ⟨0, by decide⟩ [trisectionMidRight])
      (.callF ⟨0, by decide⟩ [.var 2]))
    trisectionZero

/-- Sign-change test `t₂ :≡ f(a) * f(2*b/3 + a/3) < 0` (`lmcs_final.tex` line 2956). -/
def trisectionTest2 : Term ExtSig.ofUnaryReal :=
  .binOp .realLt
    (.binOp .realMul (.callF ⟨0, by decide⟩ [.var 1])
      (.callF ⟨0, by decide⟩ [trisectionMidLeft]))
    trisectionZero

/-- Loop guard `b₁ :≡ choose(t̃₁, t̃₂) == 1` (`lmcs_final.tex` line 2957). -/
def trisectionB1 : Term ExtSig.ofUnaryReal :=
  .binOp .intEq (.choose [trisectionTilde1, trisectionTilde2]) (.intLit 1)

/-- Branch guard `b₂ :≡ choose(t₁, t₂) == 1` (`lmcs_final.tex` line 2958). -/
def trisectionB2 : Term ExtSig.ofUnaryReal :=
  .binOp .intEq (.choose [trisectionTest1, trisectionTest2]) (.intLit 1)

/-- Left-branch update `S₂ :≡ b := 2*b/3 + a/3` (`lmcs_final.tex` line 2962). -/
def trisectionS2 : Cmd ExtSig.ofUnaryReal := .assign 2 trisectionMidLeft

/-- Right-branch update `S₃ :≡ a := b/3 + 2*a/3` (`lmcs_final.tex` line 2963). -/
def trisectionS3 : Cmd ExtSig.ofUnaryReal := .assign 1 trisectionMidRight

/-- Loop body `S₁ :≡ if b₂ then S₂ else S₃` (`lmcs_final.tex` line 2961). -/
def trisectionS1 : Cmd ExtSig.ofUnaryReal := .ite trisectionB2 trisectionS2 trisectionS3

/-- Main loop command `S :≡ while b₁ do S₁` (`lmcs_final.tex` line 2959). -/
def trisectionCmd : Cmd ExtSig.ofUnaryReal := .whileLoop trisectionB1 trisectionS1

/-- **Algorithm 9 (`Trisection`)** (`lmcs_final.tex` lines 2952–2964): real program in
`ERC({f}, ∅)` taking arbitrary interval endpoints `(a, b)` and precision `p`, returning `a`. -/
def trisectionProg : RealProgram ExtSig.ofUnaryReal where
  inputs := [(1, .real), (2, .real)]
  precVar := 0
  body := trisectionCmd
  ret := .var 1

/-- Program typing context `(p : ℤ, a : ℝ, b : ℝ)`. -/
abbrev trisectionProgCtx : Ctx := [(0, .int), (1, .real), (2, .real)]

/-- Hoare verification typing context `Γ = (p : ℤ, a : ℝ, b : ℝ, p' : ℤ)` (`lmcs_final.tex`
line 2982). -/
abbrev trisectionCtx : Ctx := [(0, .int), (1, .real), (2, .real), (3, .int)]

/-- Ghost-extended loop-body typing context `Δ = Γ, ξ : ℝ, ξ' : ℝ` (`lmcs_final.tex`
line 2996). -/
abbrev trisectionGhostCtx : Ctx := trisectionCtx ++ [(4, .real)] ++ [(5, .real)]

private lemma hasType_midLeft {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : HasType Γ trisectionMidLeft .real :=
  .binOp .addReal
    (HasType.div_real (.binOp .realMul (HasType.natReal Γ 2) (.var hb)) (HasType.natReal Γ 3))
    (HasType.div_real (.var ha) (HasType.natReal Γ 3))

private lemma hasType_midRight {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : HasType Γ trisectionMidRight .real :=
  .binOp .addReal
    (HasType.div_real (.var hb) (HasType.natReal Γ 3))
    (HasType.div_real (.binOp .realMul (HasType.natReal Γ 2) (.var ha)) (HasType.natReal Γ 3))

private lemma hasType_tilde1 {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real) :
    HasType Γ trisectionTilde1 .kleene :=
  .binOp .realLt (HasType.sub_real (.var hb) (.var ha)) (.unOp .prec (.var hp))

private lemma hasType_tilde2 {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real) :
    HasType Γ trisectionTilde2 .kleene :=
  .binOp .realLt (.unOp .prec (HasType.sub_int (.var hp) (.intLit 1)))
    (HasType.sub_real (.var hb) (.var ha))

private lemma hasType_test1 {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : HasType Γ trisectionTest1 .kleene := by
  refine .binOp .realLt (.binOp .realMul
    (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ ?_)
    (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ ?_)) (HasType.natReal Γ 0)
  · fin_cases i; exact hasType_midRight ha hb
  · fin_cases i; exact .var hb

private lemma hasType_test2 {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : HasType Γ trisectionTest2 .kleene := by
  refine .binOp .realLt (.binOp .realMul
    (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ ?_)
    (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ ?_)) (HasType.natReal Γ 0)
  · fin_cases i; exact .var ha
  · fin_cases i; exact hasType_midLeft ha hb

theorem hasType_trisectionB1 {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real) :
    HasType Γ trisectionB1 .kleene := by
  refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hasType_tilde1 hp ha hb
  · exact hasType_tilde2 hp ha hb

theorem hasType_trisectionB2 {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : HasType Γ trisectionB2 .kleene := by
  refine .binOp .intEq (.choose fun t ht ↦ ?_) (.intLit 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hasType_test1 ha hb
  · exact hasType_test2 ha hb

theorem trisectionS1_wf {Γ : Ctx} (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) : CmdWellFormed Γ trisectionS1 Γ :=
  .ite (hasType_trisectionB2 ha hb)
    (.assign (hasType_midLeft ha hb) hb)
    (.assign (hasType_midRight ha hb) ha)

theorem trisectionCmd_wf_of {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real) :
    CmdWellFormed Γ trisectionCmd Γ :=
  .whileLoop (hasType_trisectionB1 hp ha hb) (trisectionS1_wf ha hb)

theorem trisectionCmd_wf : CmdWellFormed trisectionCtx trisectionCmd trisectionCtx :=
  trisectionCmd_wf_of (by decide) (by decide) (by decide)

theorem trisectionProg_wellTyped : trisectionProg.WellTyped :=
  ⟨by simp [trisectionProg, Ctx.NoDup_def, Ctx.dom_def, inputCtx_def], trisectionProgCtx,
    trisectionCmd_wf_of (Γ := trisectionProgCtx) (by decide) (by decide) (by decide),
    .var (by decide)⟩

end TrisectionProgram

/-! ### 3. Syntactic Specification Formulas in `L({f}, ∅)` -/

section TrisectionSpec

/-- Graph atomic formula `f(x) = y` in `SpecFormula ExtSig.ofUnaryReal`. -/
def fGraph (x y : SpecRealTerm) : SpecFormula ExtSig.ofUnaryReal :=
  .graphF ⟨0, by decide⟩ (x, ()) y

@[simp] theorem eval_fGraph (f : ℝ → ℝ) (ρ : SpecEnv) (x y : SpecRealTerm) :
    (fGraph x y).eval (trisectionInterp f) ρ ↔ f (x.eval ρ) = y.eval ρ := by
  simp [fGraph, trisectionInterp, ExtInterp.ofUnaryReal_evalF]; rfl

/-- Syntactic `|u - v| < w` formula: `u - v < w ∧ v - u < w`. -/
def absSubLtFormula {sig : ExtSig} (u v w : SpecRealTerm) : SpecFormula sig :=
  .and (.realLt (.sub u v) w) (.realLt (.sub v u) w)

@[simp] theorem eval_absSubLtFormula {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (u v w : SpecRealTerm) :
    (absSubLtFormula u v w).eval I ρ ↔ |u.eval ρ - v.eval ρ| < w.eval ρ := by
  simp only [absSubLtFormula, SpecFormula.eval_and, SpecFormula.eval_realLt,
    SpecRealTerm.eval_sub, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Syntactic `|u - v| ≤ w` formula: `u - v ≤ w ∧ v - u ≤ w`. -/
def absSubLeFormula {sig : ExtSig} (u v w : SpecRealTerm) : SpecFormula sig :=
  .and (.realLe (.sub u v) w) (.realLe (.sub v u) w)

@[simp] theorem eval_absSubLeFormula {sig : ExtSig} (I : ExtInterp sig) (ρ : SpecEnv)
    (u v w : SpecRealTerm) :
    (absSubLeFormula u v w).eval I ρ ↔ |u.eval ρ - v.eval ρ| ≤ w.eval ρ := by
  simp only [absSubLeFormula, SpecFormula.eval_and, SpecFormula.eval_realLe,
    SpecRealTerm.eval_sub, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- First-order continuity formula `cont(f, aT, bT)` in `L({f}, ∅)` (`lmcs_final.tex` line 2972),
using bound real slots `100..105` (fresh relative to program variables `0..7`). -/
def contFormula (aT bT : SpecRealTerm) : SpecFormula ExtSig.ofUnaryReal :=
  .forallReal 100 (.imp (.and (.realLe aT (.var 100)) (.realLe (.var 100) bT))
    (.forallReal 101 (.imp (.realLt .zero (.var 101))
      (.existsReal 102 (.and (.realLt .zero (.var 102))
        (.forallReal 103
          (.imp (.and (.and (.realLe aT (.var 103)) (.realLe (.var 103) bT))
              (absSubLtFormula (.var 103) (.var 100) (.var 102)))
            (.existsReal 104 (.existsReal 105
              (.and (fGraph (.var 100) (.var 104))
                (.and (fGraph (.var 103) (.var 105))
                  (absSubLtFormula (.var 105) (.var 104) (.var 101)))))))))))))

/-- First-order sign-change formula `f(aT) · f(bT) < 0` in `L({f}, ∅)`. -/
def signChangeFormula (aT bT : SpecRealTerm) : SpecFormula ExtSig.ofUnaryReal :=
  .existsReal 100 (.existsReal 101
    (.and (fGraph aT (.var 100))
      (.and (fGraph bT (.var 101))
        (.realLt (.mul (.var 100) (.var 101)) .zero))))

/-- First-order unique-interior-root formula `∃! x, aT < x < bT ∧ f(x) = 0` in `L({f}, ∅)`. -/
def uniqRootFormula (aT bT : SpecRealTerm) : SpecFormula ExtSig.ofUnaryReal :=
  .existsReal 100
    (.and (.realLt aT (.var 100))
      (.and (.realLt (.var 100) bT)
        (.and (fGraph (.var 100) .zero)
          (.forallReal 101
            (.imp (.and (.realLt aT (.var 101))
                (.and (.realLt (.var 101) bT) (fGraph (.var 101) .zero)))
              (.realEq (.var 101) (.var 100)))))))

/-- Syntactic `uniq(f, aT, bT)` formula (`lmcs_final.tex` line 2971) in `L({f}, ∅)`. -/
def uniqFormula (aT bT : SpecRealTerm) : SpecFormula ExtSig.ofUnaryReal :=
  .and (contFormula aT bT) (.and (signChangeFormula aT bT) (uniqRootFormula aT bT))

private lemma realTerm_eval_setReal_of_fresh {t : SpecRealTerm} {k : ℕ}
    (hk : k ∉ t.freeVars.2) (ρ : SpecEnv) (r : ℝ) :
    t.eval (ρ.setReal k r) = t.eval ρ :=
  SpecRealTerm.eval_congr_of_freeVars (fun _ _ ↦ rfl) fun j hj ↦ by
    have hne : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [SpecEnv.setReal_realVar, Function.update_of_ne hne]

theorem eval_contFormula (f : ℝ → ℝ) (ρ : SpecEnv) {aT bT : SpecRealTerm}
    (ha : ∀ k ≥ 100, k ∉ aT.freeVars.2) (hb : ∀ k ≥ 100, k ∉ bT.freeVars.2) :
    (contFormula aT bT).eval (trisectionInterp f) ρ ↔
      ContinuousOn f (Set.Icc (aT.eval ρ) (bT.eval ρ)) := by
  have ha100 : ∀ r, aT.eval (ρ.setReal 100 r) = aT.eval ρ :=
    fun r ↦ realTerm_eval_setReal_of_fresh (ha 100 (by omega)) ρ r
  have hb100 : ∀ r, bT.eval (ρ.setReal 100 r) = bT.eval ρ :=
    fun r ↦ realTerm_eval_setReal_of_fresh (hb 100 (by omega)) ρ r
  have ha4 : ∀ x ε δ x',
      aT.eval ((((ρ.setReal 100 x).setReal 101 ε).setReal 102 δ).setReal 103 x') = aT.eval ρ := by
    intro x ε δ x'
    rw [realTerm_eval_setReal_of_fresh (ha 103 (by omega)),
      realTerm_eval_setReal_of_fresh (ha 102 (by omega)),
      realTerm_eval_setReal_of_fresh (ha 101 (by omega)), ha100]
  have hb4 : ∀ x ε δ x',
      bT.eval ((((ρ.setReal 100 x).setReal 101 ε).setReal 102 δ).setReal 103 x') = bT.eval ρ := by
    intro x ε δ x'
    rw [realTerm_eval_setReal_of_fresh (hb 103 (by omega)),
      realTerm_eval_setReal_of_fresh (hb 102 (by omega)),
      realTerm_eval_setReal_of_fresh (hb 101 (by omega)), hb100]
  rw [Metric.continuousOn_iff]
  simp only [contFormula, SpecFormula.eval_forallReal, SpecFormula.eval_existsReal,
    SpecFormula.eval_imp, SpecFormula.eval_and, SpecFormula.eval_realLe, SpecFormula.eval_realLt,
    SpecRealTerm.eval_zero, SpecRealTerm.eval_var, eval_absSubLtFormula, eval_fGraph,
    SpecEnv.setReal_realVar, ha100, hb100, ha4, hb4, Set.mem_Icc, Real.dist_eq]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun ε ↦ imp_congr_right fun _ ↦
      exists_congr fun δ ↦ and_congr_right fun _ ↦
        forall_congr' fun x' ↦ ?_
  have h100 : Function.update (Function.update (Function.update (Function.update ρ.realVar 100 x)
      101 ε) 102 δ) 103 x' 100 = x := by simp
  have h102 : Function.update (Function.update (Function.update (Function.update ρ.realVar 100 x)
      101 ε) 102 δ) 103 x' 102 = δ := by simp
  have h103 : Function.update (Function.update (Function.update (Function.update ρ.realVar 100 x)
      101 ε) 102 δ) 103 x' 103 = x' := by simp
  rw [h100, h102, h103]
  constructor
  · intro h hx' hlt
    obtain ⟨y, y', hy, hy', hdist⟩ := h ⟨hx', hlt⟩
    have hu100 : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ.realVar 100 x) 101 ε) 102 δ) 103 x')
        104 y) 105 y' 100 = x := by simp
    have hu101 : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ.realVar 100 x) 101 ε) 102 δ) 103 x')
        104 y) 105 y' 101 = ε := by simp
    have hu103 : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ.realVar 100 x) 101 ε) 102 δ) 103 x')
        104 y) 105 y' 103 = x' := by simp
    have hu104 : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ.realVar 100 x) 101 ε) 102 δ) 103 x')
        104 y) 105 y' 104 = y := by simp
    have hu105 : Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update ρ.realVar 100 x) 101 ε) 102 δ) 103 x')
        104 y) 105 y' 105 = y' := by simp
    rw [hu100, hu104] at hy
    rw [hu103, hu105] at hy'
    rw [hu105, hu104, hu101] at hdist
    rwa [hy, hy']
  · intro h ⟨hx', hlt⟩
    refine ⟨f x, f x', ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using h hx' hlt

theorem eval_signChangeFormula (f : ℝ → ℝ) (ρ : SpecEnv) {aT bT : SpecRealTerm}
    (ha : ∀ k ≥ 100, k ∉ aT.freeVars.2) (hb : ∀ k ≥ 100, k ∉ bT.freeVars.2) :
    (signChangeFormula aT bT).eval (trisectionInterp f) ρ ↔ f (aT.eval ρ) * f (bT.eval ρ) < 0 := by
  simp only [signChangeFormula, SpecFormula.eval_existsReal, SpecFormula.eval_and,
    SpecFormula.eval_realLt, SpecRealTerm.eval_mul, SpecRealTerm.eval_var, SpecRealTerm.eval_zero,
    eval_fGraph, SpecEnv.setReal_realVar]
  have ha' : ∀ ya yb, aT.eval ((ρ.setReal 100 ya).setReal 101 yb) = aT.eval ρ := fun ya yb ↦ by
    rw [realTerm_eval_setReal_of_fresh (ha 101 (by omega)),
      realTerm_eval_setReal_of_fresh (ha 100 (by omega))]
  have hb' : ∀ ya yb, bT.eval ((ρ.setReal 100 ya).setReal 101 yb) = bT.eval ρ := fun ya yb ↦ by
    rw [realTerm_eval_setReal_of_fresh (hb 101 (by omega)),
      realTerm_eval_setReal_of_fresh (hb 100 (by omega))]
  constructor
  · rintro ⟨ya, yb, hya, hyb, hlt⟩
    rw [ha'] at hya; rw [hb'] at hyb
    have hne : (100 : ℕ) ≠ 101 := by decide
    simp only [Function.update_of_ne hne, Function.update_self] at hya hyb hlt
    rwa [hya, hyb]
  · intro hlt
    refine ⟨f (aT.eval ρ), f (bT.eval ρ), ?_, ?_, ?_⟩
    · rw [ha']; simp
    · rw [hb']; simp
    · simpa [Function.update_of_ne (by decide : (100 : ℕ) ≠ 101)] using hlt

theorem eval_uniqRootFormula (f : ℝ → ℝ) (ρ : SpecEnv) {aT bT : SpecRealTerm}
    (ha : ∀ k ≥ 100, k ∉ aT.freeVars.2) (hb : ∀ k ≥ 100, k ∉ bT.freeVars.2) :
    (uniqRootFormula aT bT).eval (trisectionInterp f) ρ ↔
      ∃! z : ℝ, aT.eval ρ < z ∧ z < bT.eval ρ ∧ f z = 0 := by
  have ha1 : ∀ x, aT.eval (ρ.setReal 100 x) = aT.eval ρ :=
    fun x ↦ realTerm_eval_setReal_of_fresh (ha 100 (by omega)) ρ x
  have hb1 : ∀ x, bT.eval (ρ.setReal 100 x) = bT.eval ρ :=
    fun x ↦ realTerm_eval_setReal_of_fresh (hb 100 (by omega)) ρ x
  have ha2 : ∀ x y, aT.eval ((ρ.setReal 100 x).setReal 101 y) = aT.eval ρ := fun x y ↦ by
    rw [realTerm_eval_setReal_of_fresh (ha 101 (by omega)), ha1]
  have hb2 : ∀ x y, bT.eval ((ρ.setReal 100 x).setReal 101 y) = bT.eval ρ := fun x y ↦ by
    rw [realTerm_eval_setReal_of_fresh (hb 101 (by omega)), hb1]
  simp only [uniqRootFormula, SpecFormula.eval_existsReal, SpecFormula.eval_forallReal,
    SpecFormula.eval_imp, SpecFormula.eval_and, SpecFormula.eval_realLt, SpecFormula.eval_realEq,
    SpecRealTerm.eval_var, SpecRealTerm.eval_zero,
    eval_fGraph, SpecEnv.setReal_realVar, ha1, hb1, ha2, hb2,
    Function.update_of_ne (by decide : (100 : ℕ) ≠ 101), Function.update_self, ExistsUnique]
  refine exists_congr fun z ↦ ?_
  constructor
  · rintro ⟨h1, h2, h3, hu⟩; exact ⟨⟨h1, h2, h3⟩, fun y ⟨hy1, hy2, hy3⟩ ↦ hu y ⟨hy1, hy2, hy3⟩⟩
  · rintro ⟨⟨h1, h2, h3⟩, hu⟩; exact ⟨h1, h2, h3, fun y ⟨hy1, hy2, hy3⟩ ↦ hu y ⟨hy1, hy2, hy3⟩⟩

theorem eval_uniqFormula (f : ℝ → ℝ) (ρ : SpecEnv) {aT bT : SpecRealTerm}
    (ha : ∀ k ≥ 100, k ∉ aT.freeVars.2) (hb : ∀ k ≥ 100, k ∉ bT.freeVars.2) :
    (uniqFormula aT bT).eval (trisectionInterp f) ρ ↔ uniq f (aT.eval ρ) (bT.eval ρ) := by
  simp only [uniqFormula, SpecFormula.eval_and, eval_contFormula f ρ ha hb,
    eval_signChangeFormula f ρ ha hb, eval_uniqRootFormula f ρ ha hb, uniq]

/-- Loop invariant `I := (p = p' ∧ uniq(f, a, b))` (`lmcs_final.tex` line 2991). -/
def trisectionInv : SpecFormula ExtSig.ofUnaryReal :=
  .and (.intEq (.var 0) (.var 3)) (uniqFormula (.var (arrSlot 1 0)) (.var (arrSlot 2 0)))

/-- Loop variant `V := b - a - 2^{p-1}` (`lmcs_final.tex` line 2991). -/
def trisectionV : SpecRealTerm :=
  .sub (.sub (.var (arrSlot 2 0)) (.var (arrSlot 1 0))) (.iota (.sub (.var 0) .one))

/-- Lower bound on variant decrement `L := 2^{p-3}` (tightening `2^{p-2}` from `lmcs_final.tex`
line 2992 so `(1/3)(b - a) > (4/3) 2^{p-3} > 2^{p-3}` whenever `b - a > 2^{p-1}`). -/
def trisectionL : SpecRealTerm :=
  .iota (.sub (.var 0) (.ofNat 3))

/-- Desired postcondition `∃! z, f(z) = 0 ∧ a < z < b ∧ |a - z| ≤ 2^{p'}` (`lmcs_final.tex`
line 2980). -/
def trisectionPost : SpecFormula ExtSig.ofUnaryReal :=
  .existsReal 100
    (.and (fGraph (.var 100) .zero)
      (.and (.realLt (.var (arrSlot 1 0)) (.var 100))
        (.and (.realLt (.var 100) (.var (arrSlot 2 0)))
          (.and (absSubLeFormula (.var (arrSlot 1 0)) (.var 100) (.iota (.var 3)))
            (.forallReal 101
              (.imp
                (.and (fGraph (.var 101) .zero)
                  (.and (.realLt (.var (arrSlot 1 0)) (.var 101))
                    (.and (.realLt (.var 101) (.var (arrSlot 2 0)))
                      (absSubLeFormula (.var (arrSlot 1 0)) (.var 101) (.iota (.var 3))))))
                (.realEq (.var 101) (.var 100))))))))

private lemma arrSlot1_lt : arrSlot 1 0 < 100 := by decide
private lemma arrSlot2_lt : arrSlot 2 0 < 100 := by decide

theorem eval_trisectionInv (f : ℝ → ℝ) (ρ : SpecEnv) :
    trisectionInv.eval (trisectionInterp f) ρ ↔
      ρ.intVar 0 = ρ.intVar 3 ∧ uniq f (ρ.realVar (arrSlot 1 0)) (ρ.realVar (arrSlot 2 0)) := by
  have h1 : ∀ k ≥ 100, k ∉ (SpecRealTerm.var (arrSlot 1 0)).freeVars.2 := fun k hk hmem ↦ by
    simp only [SpecRealTerm.freeVars_var, List.mem_singleton] at hmem
    have := arrSlot1_lt; omega
  have h2 : ∀ k ≥ 100, k ∉ (SpecRealTerm.var (arrSlot 2 0)).freeVars.2 := fun k hk hmem ↦ by
    simp only [SpecRealTerm.freeVars_var, List.mem_singleton] at hmem
    have := arrSlot2_lt; omega
  simp only [trisectionInv, SpecFormula.eval_and, SpecFormula.eval_intEq, SpecIntTerm.eval_var,
    SpecRealTerm.eval_var, eval_uniqFormula f ρ h1 h2]

theorem eval_trisectionPost (f : ℝ → ℝ) (ρ : SpecEnv) :
    trisectionPost.eval (trisectionInterp f) ρ ↔
      ∃! z : ℝ, f z = 0 ∧ ρ.realVar (arrSlot 1 0) < z ∧ z < ρ.realVar (arrSlot 2 0) ∧
        |ρ.realVar (arrSlot 1 0) - z| ≤ iota (ρ.intVar 3) := by
  have hne1 : arrSlot 1 0 ≠ 100 := by decide
  have hne2 : arrSlot 2 0 ≠ 100 := by decide
  have hne1' : arrSlot 1 0 ≠ 101 := by decide
  have hne2' : arrSlot 2 0 ≠ 101 := by decide
  simp only [trisectionPost, SpecFormula.eval_existsReal, SpecFormula.eval_forallReal,
    SpecFormula.eval_imp, SpecFormula.eval_and, SpecFormula.eval_realLt, SpecFormula.eval_realEq,
    SpecRealTerm.eval_var, SpecRealTerm.eval_zero, SpecRealTerm.eval_iota, SpecIntTerm.eval_var,
    eval_fGraph, eval_absSubLeFormula, SpecEnv.setReal_realVar,
    SpecEnv.setReal_intVar, Function.update_of_ne hne1, Function.update_of_ne hne2,
    Function.update_of_ne hne1', Function.update_of_ne hne2',
    Function.update_of_ne (by decide : (100 : ℕ) ≠ 101), Function.update_self, ExistsUnique]
  refine exists_congr fun z ↦ ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, hu⟩
    exact ⟨⟨h1, h2, h3, h4⟩, fun y ⟨hy1, hy2, hy3, hy4⟩ ↦ hu y ⟨hy1, hy2, hy3, hy4⟩⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hu⟩
    exact ⟨h1, h2, h3, h4, fun y ⟨hy1, hy2, hy3, hy4⟩ ↦ hu y ⟨hy1, hy2, hy3, hy4⟩⟩

end TrisectionSpec

/-! ### 4. Full Syntactic Hoare Logic Derivation (`HoareDeriv`) and Soundness -/

section TrisectionDerivation

private lemma eval_midLeft {Γ : Ctx} (f : ℝ → ℝ) {ha : Γ.lookup 1 = some .real}
    {hb : Γ.lookup 2 = some .real} (σ : State Γ) :
    evalTerm (trisectionInterp f) trisectionMidLeft (hasType_midLeft ha hb) σ =
      PlotkinFlat.pure (2 * σ.getVar hb / 3 + σ.getVar ha / 3) := by
  dsimp only [trisectionMidLeft, trisectionTwo, trisectionThree]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have h1 := evalTerm_div_real (trisectionInterp f)
    (.binOp .realMul (HasType.natReal Γ 2) (.var hb)) (HasType.natReal Γ 3)
    (evalTerm_mul_real (trisectionInterp f) (HasType.natReal Γ 2) (.var hb)
      (evalTerm_natReal _ 2 σ) (evalTerm_var _ hb σ))
    (evalTerm_natReal _ 3 σ) (by norm_num)
  have h2 := evalTerm_div_real (trisectionInterp f) (.var ha) (HasType.natReal Γ 3)
    (evalTerm_var _ ha σ) (evalTerm_natReal _ 3 σ) (by norm_num)
  simpa using evalTerm_add_real (trisectionInterp f) _ _ h1 h2

private lemma eval_midRight {Γ : Ctx} (f : ℝ → ℝ) {ha : Γ.lookup 1 = some .real}
    {hb : Γ.lookup 2 = some .real} (σ : State Γ) :
    evalTerm (trisectionInterp f) trisectionMidRight (hasType_midRight ha hb) σ =
      PlotkinFlat.pure (σ.getVar hb / 3 + 2 * σ.getVar ha / 3) := by
  dsimp only [trisectionMidRight, trisectionTwo, trisectionThree]
  have h1 := evalTerm_div_real (trisectionInterp f) (.var hb) (HasType.natReal Γ 3)
    (evalTerm_var _ hb σ) (evalTerm_natReal _ 3 σ) (by norm_num)
  have h2 := evalTerm_div_real (trisectionInterp f)
    (.binOp .realMul (HasType.natReal Γ 2) (.var ha)) (HasType.natReal Γ 3)
    (evalTerm_mul_real (trisectionInterp f) (HasType.natReal Γ 2) (.var ha)
      (evalTerm_natReal _ 2 σ) (evalTerm_var _ ha σ))
    (evalTerm_natReal _ 3 σ) (by norm_num)
  simpa using evalTerm_add_real (trisectionInterp f) _ _ h1 h2

private lemma evalArgsTuple_singleton_real {sig : ExtSig} (I : ExtInterp sig) {Γ : Ctx}
    {t : Term sig} (ht : HasType Γ t .real) (σ : State Γ)
    (hlen : [t].length = ([InputTy.real] : List InputTy).length)
    (hargs : ∀ i : Fin [t].length, HasType Γ [t][i] ([InputTy.real][i.1]'(by simp)).toTy)
    {r : ℝ} (et : evalTerm I t ht σ = PlotkinFlat.pure r) :
    evalArgsTuple I [InputTy.real] [t] hlen hargs σ = PlotkinFlat.pure (r, PUnit.unit) := by
  rw [evalArgsTuple_cons, evalArgsTuple_nil]
  have h0 : evalTerm I t (hargs ⟨0, by simp⟩) σ = PlotkinFlat.pure r := et
  exact (congrArg (fun p ↦ PlotkinFlat.extPair (fun (v : InputTy.real.Val) (vs : PUnit) ↦
    PlotkinFlat.pure (v, vs)) p (PlotkinFlat.pure PUnit.unit)) h0).trans
    (PlotkinFlat.extPair_pure (X := InputTy.real.Val) _ r PUnit.unit)

private lemma eval_callF_unary {Γ : Ctx} (f : ℝ → ℝ) {t : Term ExtSig.ofUnaryReal}
    (ht : HasType Γ t .real) {σ : State Γ} {r : ℝ}
    (et : evalTerm (trisectionInterp f) t ht σ = PlotkinFlat.pure r)
    (hcall : HasType Γ (.callF ⟨0, by decide⟩ [t]) .real) :
    evalTerm (trisectionInterp f) (.callF ⟨0, by decide⟩ [t]) hcall σ =
      PlotkinFlat.pure (f r) := by
  cases hcall with
  | callF hlen hargs =>
    rw [evalTerm_callF (trisectionInterp f) hlen hargs σ]
    have htu : evalArgsTuple (trisectionInterp f) (ExtSig.ofUnaryReal.fArity ⟨0, by decide⟩)
        [t] hlen hargs σ = PlotkinFlat.pure (r, PUnit.unit) :=
      evalArgsTuple_singleton_real (trisectionInterp f) ht σ hlen hargs et
    exact (congrArg
      (PlotkinFlat.ext (PlotkinFlat.embed ((trisectionInterp f).evalF ⟨0, by decide⟩)))
      htu).trans ((PlotkinFlat.ext_pure _ _).trans (PlotkinFlat.embed_val _ rfl))

private lemma iota_pred_eq_half (p : ℤ) : iota (p - 1) = iota p / 2 := by
  have h : iota p = 2 * iota (p - 1) := by
    have h1 : iota p = iota ((p - 1) + 1) := by congr 1; omega
    rw [h1, iota_add]; norm_num [iota_def]; ring
  linarith

private lemma eval_b1_props {Γ : Ctx} (f : ℝ → ℝ) {hp : Γ.lookup 0 = some .int}
    {ha : Γ.lookup 1 = some .real} {hb : Γ.lookup 2 = some .real} (σ : State Γ) :
    let b1 := evalTerm (trisectionInterp f) trisectionB1 (hasType_trisectionB1 hp ha hb) σ
    Flat.bot ∉ b1 ∧ Flat.val Kleene.uu ∉ b1 ∧
      (Flat.val Kleene.tt ∈ b1 ↔ iota (σ.getVar hp - 1) < σ.getVar hb - σ.getVar ha) ∧
      (Flat.val Kleene.ff ∈ b1 ↔ σ.getVar hb - σ.getVar ha < iota (σ.getVar hp)) := by
  have et1 : evalTerm (trisectionInterp f) trisectionTilde1 (hasType_tilde1 hp ha hb) σ =
      PlotkinFlat.pure (ercLt (σ.getVar hb - σ.getVar ha) (iota (σ.getVar hp))) :=
    evalTerm_realLt _ _ _
      (evalTerm_sub_real _ (.var hb) (.var ha) (evalTerm_var _ hb σ) (evalTerm_var _ ha σ))
      (evalTerm_prec _ (.var hp) (evalTerm_var _ hp σ))
  have et2 : evalTerm (trisectionInterp f) trisectionTilde2 (hasType_tilde2 hp ha hb) σ =
      PlotkinFlat.pure (ercLt (iota (σ.getVar hp - 1)) (σ.getVar hb - σ.getVar ha)) :=
    evalTerm_realLt _ _ _
      (evalTerm_prec _ _ (evalTerm_sub_int _ (.var hp) (.intLit 1)
        (evalTerm_var _ hp σ) (evalTerm_intLit _ 1 σ)))
      (evalTerm_sub_real _ (.var hb) (.var ha) (evalTerm_var _ hb σ) (evalTerm_var _ ha σ))
  have htot : ercLt (σ.getVar hb - σ.getVar ha) (iota (σ.getVar hp)) = .tt ∨
      ercLt (iota (σ.getVar hp - 1)) (σ.getVar hb - σ.getVar ha) = .tt := by
    by_cases hlt : σ.getVar hb - σ.getVar ha < iota (σ.getVar hp)
    · exact Or.inl (by simp [ercLt_def, hlt])
    · have hgt : iota (σ.getVar hp - 1) < σ.getVar hb - σ.getVar ha := by
        rw [iota_pred_eq_half]; have := iota_pos (σ.getVar hp); linarith
      exact Or.inr (by simp [ercLt_def, hgt])
  obtain ⟨hnb, hnuu, htt, hff⟩ :=
    evalTerm_choose2_eq_one (trisectionInterp f) (hasType_tilde1 hp ha hb)
      (hasType_tilde2 hp ha hb) (h := hasType_trisectionB1 hp ha hb) et1 et2 htot
  refine ⟨hnb, hnuu, htt.trans ?_, hff.trans ?_⟩
  · simp [ercLt_eq_tt_iff]
  · simp [ercLt_eq_tt_iff]

private lemma eval_b2_props {Γ : Ctx} (f : ℝ → ℝ) {ha : Γ.lookup 1 = some .real}
    {hb : Γ.lookup 2 = some .real} (σ : State Γ)
    (huniq : uniq f (σ.getVar ha) (σ.getVar hb)) :
    let b2 := evalTerm (trisectionInterp f) trisectionB2 (hasType_trisectionB2 ha hb) σ
    Flat.bot ∉ b2 ∧ Flat.val Kleene.uu ∉ b2 ∧
      (Flat.val Kleene.tt ∈ b2 ↔
        f (σ.getVar ha) * f (2 * σ.getVar hb / 3 + σ.getVar ha / 3) < 0) ∧
      (Flat.val Kleene.ff ∈ b2 ↔
        f (σ.getVar hb / 3 + 2 * σ.getVar ha / 3) * f (σ.getVar hb) < 0) := by
  have et1 : evalTerm (trisectionInterp f) trisectionTest1 (hasType_test1 ha hb) σ =
      PlotkinFlat.pure (ercLt (f (σ.getVar hb / 3 + 2 * σ.getVar ha / 3) * f (σ.getVar hb)) 0) := by
    dsimp only [trisectionTest1, trisectionZero]
    have hm := eval_midRight f (ha := ha) (hb := hb) σ
    have hf1 := eval_callF_unary f (hasType_midRight ha hb) hm
      (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ by fin_cases i; exact hasType_midRight ha hb)
    have hf2 := eval_callF_unary f (.var hb) (evalTerm_var _ hb σ)
      (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ by fin_cases i; exact .var hb)
    simpa using evalTerm_realLt (trisectionInterp f) _ (HasType.natReal Γ 0)
      (evalTerm_mul_real _ _ _ hf1 hf2) (evalTerm_natReal _ 0 σ)
  have et2 : evalTerm (trisectionInterp f) trisectionTest2 (hasType_test2 ha hb) σ =
      PlotkinFlat.pure (ercLt (f (σ.getVar ha) * f (2 * σ.getVar hb / 3 + σ.getVar ha / 3)) 0) := by
    dsimp only [trisectionTest2, trisectionZero]
    have hm := eval_midLeft f (ha := ha) (hb := hb) σ
    have hf1 := eval_callF_unary f (.var ha) (evalTerm_var _ ha σ)
      (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ by fin_cases i; exact .var ha)
    have hf2 := eval_callF_unary f (hasType_midLeft ha hb) hm
      (.callF (idx := ⟨0, by decide⟩) rfl fun i ↦ by fin_cases i; exact hasType_midLeft ha hb)
    simpa using evalTerm_realLt (trisectionInterp f) _ (HasType.natReal Γ 0)
      (evalTerm_mul_real _ _ _ hf1 hf2) (evalTerm_natReal _ 0 σ)
  have htot : ercLt (f (σ.getVar hb / 3 + 2 * σ.getVar ha / 3) * f (σ.getVar hb)) 0 = .tt ∨
      ercLt (f (σ.getVar ha) * f (2 * σ.getVar hb / 3 + σ.getVar ha / 3)) 0 = .tt := by
    rcases trisection_sign_dichotomy huniq with h | h
    · exact Or.inl (by simp [ercLt_def, h])
    · exact Or.inr (by simp [ercLt_def, h])
  obtain ⟨hnb, hnuu, htt, hff⟩ :=
    evalTerm_choose2_eq_one (trisectionInterp f) (hasType_test1 ha hb)
      (hasType_test2 ha hb) (h := hasType_trisectionB2 ha hb) et1 et2 htot
  refine ⟨hnb, hnuu, htt.trans ?_, hff.trans ?_⟩
  · simp [ercLt_eq_tt_iff]
  · simp [ercLt_eq_tt_iff]

private lemma varsInCtx_trisectionInv {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real)
    (hp' : Γ.lookup 3 = some .int) : trisectionInv.VarsInCtx Γ := by
  have hfv : trisectionInv.freeVars = ([0, 3], [arrSlot 1 0, arrSlot 2 0, arrSlot 1 0, arrSlot 2 0,
      arrSlot 1 0, arrSlot 2 0, arrSlot 1 0, arrSlot 2 0, arrSlot 1 0, arrSlot 2 0], []) := by
    decide
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hfv] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> assumption
  · rw [hfv] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inl ⟨1, ha, rfl⟩ | exact Or.inl ⟨2, hb, rfl⟩
  · rw [hfv] at hk; cases hk

private lemma varsInCtx_trisectionV {Γ : Ctx} (hp : Γ.lookup 0 = some .int)
    (ha : Γ.lookup 1 = some .real) (hb : Γ.lookup 2 = some .real) :
    trisectionV.VarsInCtx Γ := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have : k ∈ ([0] : List ℕ) := by simpa [trisectionV, SpecRealTerm.freeVars_var,
    SpecRealTerm.freeVars_zero, SpecRealTerm.freeVars_one, SpecRealTerm.freeVars_add,
    SpecRealTerm.freeVars_sub, SpecRealTerm.freeVars_mul, SpecRealTerm.freeVars_neg,
    SpecRealTerm.freeVars_iota, SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_zero,
    SpecIntTerm.freeVars_one, SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub,
    SpecIntTerm.freeVars_neg, SpecIntTerm.freeVars_floorLog2Abs]
      using hk
    simp only [List.mem_singleton] at this; subst this; exact hp
  · have : k ∈ ([arrSlot 2 0, arrSlot 1 0] : List ℕ) := by
      simpa [trisectionV, SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_zero,
        SpecRealTerm.freeVars_one, SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub,
        SpecRealTerm.freeVars_mul, SpecRealTerm.freeVars_neg, SpecRealTerm.freeVars_iota,
        SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_zero, SpecIntTerm.freeVars_one,
        SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, SpecIntTerm.freeVars_neg,
        SpecIntTerm.freeVars_floorLog2Abs] using hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · exact Or.inl ⟨2, hb, rfl⟩
    · exact Or.inl ⟨1, ha, rfl⟩

private lemma varsInCtx_trisectionL {Γ : Ctx} (hp : Γ.lookup 0 = some .int) :
    trisectionL.VarsInCtx Γ := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have : k ∈ ([0] : List ℕ) := by
      simpa [trisectionL, SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_zero,
        SpecRealTerm.freeVars_one, SpecRealTerm.freeVars_add, SpecRealTerm.freeVars_sub,
        SpecRealTerm.freeVars_mul, SpecRealTerm.freeVars_neg, SpecRealTerm.freeVars_iota,
        SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_zero, SpecIntTerm.freeVars_one,
        SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, SpecIntTerm.freeVars_neg,
        SpecIntTerm.freeVars_floorLog2Abs, SpecIntTerm.ofNat_zero, SpecIntTerm.ofNat_one,
        SpecIntTerm.ofNat_add_two] using hk
    simp only [List.mem_singleton] at this; subst this; exact hp
  · simp [trisectionL, SpecRealTerm.freeVars_iota,
    SpecIntTerm.freeVars_var, SpecIntTerm.freeVars_one,
    SpecIntTerm.freeVars_add, SpecIntTerm.freeVars_sub, SpecIntTerm.ofNat_one,
    SpecIntTerm.ofNat_add_two] at hk

private lemma restrictEq_setVar {Γ Δ : Ctx} (hnd : Γ.NoDup) (hext : ∃ R, Δ = Γ ++ R)
    (σ : State Δ) {x : Var} {τ : Ty} (hx : Γ.lookup x = some τ) (hxΔ : Δ.lookup x = some τ)
    (v : τ.Val) :
    State.restrictEq hext (σ.setVar hxΔ v) = (State.restrictEq hext σ).setVar hx v := by
  refine State.ext_of_getVar hnd fun y σy hy ↦ ?_
  have hyΔ : Δ.lookup y = some σy := ctxLookup_of_exists_append hext hy
  rw [State.restrictEq_getVar hext _ hy hyΔ]
  by_cases hyx : y = x
  · subst hyx; have hσ : σy = τ := Option.some.inj (hy.symm.trans hx); subst hσ
    rw [State.getVar_setVar_self, State.getVar_setVar_self]
  · rw [State.getVar_setVar_ne σ hxΔ hyΔ (Ne.symm hyx) v,
      State.getVar_setVar_ne _ hx hy (Ne.symm hyx) v,
      State.restrictEq_getVar hext σ hy hyΔ]

/-- Parametric syntactic Hoare-logic derivation of Algorithm 9 (`Trisection`) on any context `Γ`
containing `p, a, b, p'` and fresh ghosts `ξ = 4, ξ' = 5`, preserving an extra monotonic interval
bound `extra`. Instantiating `extra = ⊤` yields the exact 4-variable Section 7 derivation;
instantiating `extra = (a₀ ≤ a ∧ b ≤ b₀)` directly yields full program realizability. -/
theorem trisection_hoare_deriv_param (f : ℝ → ℝ) {Γ : Ctx} (hnd : Γ.NoDup)
    (hp : Γ.lookup 0 = some .int) (ha : Γ.lookup 1 = some .real)
    (hb : Γ.lookup 2 = some .real) (hp' : Γ.lookup 3 = some .int)
    (h4 : 4 ∉ Γ.dom) (h5 : 5 ∉ Γ.dom)
    (extra : SpecFormula ExtSig.ofUnaryReal) (hex_ctx : extra.VarsInCtx Γ)
    (hex_left : ∀ σ : State Γ,
      extra.eval (trisectionInterp f) σ.toSpecEnv →
      σ.getVar ha < σ.getVar hb →
      extra.eval (trisectionInterp f)
        (σ.setVar hb (2 * σ.getVar hb / 3 + σ.getVar ha / 3)).toSpecEnv)
    (hex_right : ∀ σ : State Γ,
      extra.eval (trisectionInterp f) σ.toSpecEnv →
      σ.getVar ha < σ.getVar hb →
      extra.eval (trisectionInterp f)
        (σ.setVar ha (σ.getVar hb / 3 + 2 * σ.getVar ha / 3)).toSpecEnv) :
    HoareDeriv (trisectionInterp f) (.and trisectionInv extra) trisectionCmd
      (trisectionCmd_wf_of hp ha hb) (.and trisectionPost extra) := by
  let I := trisectionInterp f
  let inv : SpecFormula ExtSig.ofUnaryReal := .and trisectionInv extra
  let Δ : Ctx := Γ ++ [(4, Ty.real)] ++ [(5, Ty.real)]
  have hpΔ : Δ.lookup 0 = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hp)
  have haΔ : Δ.lookup 1 = some .real := Ctx.lookup_append_left (Ctx.lookup_append_left ha)
  have hbΔ : Δ.lookup 2 = some .real := Ctx.lookup_append_left (Ctx.lookup_append_left hb)
  have hp'Δ : Δ.lookup 3 = some .int := Ctx.lookup_append_left (Ctx.lookup_append_left hp')
  have h4Δ : Δ.lookup 4 = some .real := Ctx.lookup_append_left (Ctx.lookup_concat_self h4)
  have h5_dom : 5 ∉ (Γ ++ [(4, Ty.real)]).dom := by
    rw [Ctx.dom_def, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton]
    exact not_or.mpr ⟨h5, by decide⟩
  have h5Δ : Δ.lookup 5 = some .real := Ctx.lookup_concat_self h5_dom
  have hinv_ctx : inv.VarsInCtx Γ := by
    have h1 := varsInCtx_trisectionInv hp ha hb hp'
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [inv, SpecFormula.freeVars_and, List.mem_append] at hk
      exact hk.elim (h1.1 k) (hex_ctx.1 k)
    · simp only [inv, SpecFormula.freeVars_and, List.mem_append] at hk
      exact hk.elim (h1.2.1 k) (hex_ctx.2.1 k)
    · simp only [inv, SpecFormula.freeVars_and, List.mem_append] at hk
      exact hk.elim (h1.2.2 k) (hex_ctx.2.2 k)
  have hV_ctx : trisectionV.VarsInCtx Γ := varsInCtx_trisectionV hp ha hb
  have hL_ctx : trisectionL.VarsInCtx Γ := varsInCtx_trisectionL hp
  let Q : SpecFormula ExtSig.ofUnaryReal :=
    .and inv
      (.and (.realLe trisectionV (.sub (.var (arrSlot 4 0)) (.var (arrSlot 5 0))))
        (.realEq trisectionL (.var (arrSlot 5 0))))
  have hQ_ctx : Q.VarsInCtx Δ := by
    have hsub : CtxSub Γ Δ := fun hx ↦ Ctx.lookup_append_left (Ctx.lookup_append_left hx)
    have hinvΔ : inv.VarsInCtx Δ :=
      ⟨fun k hk ↦ hsub (hinv_ctx.1 k hk),
        fun k hk ↦ (hinv_ctx.2.1 k hk).elim
          (fun ⟨x, hx, he⟩ ↦ Or.inl ⟨x, hsub hx, he⟩)
          (fun ⟨x, n, i, hx, he⟩ ↦ Or.inr ⟨x, n, i, hsub hx, he⟩),
        fun k hk ↦ hsub (hinv_ctx.2.2 k hk)⟩
    have hVΔ : trisectionV.VarsInCtx Δ := varsInCtx_trisectionV hpΔ haΔ hbΔ
    have hLΔ : trisectionL.VarsInCtx Δ := varsInCtx_trisectionL hpΔ
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Q, SpecFormula.realLe_def, SpecFormula.freeVars_realEq,
      SpecFormula.freeVars_realLt, SpecFormula.freeVars_not, SpecFormula.freeVars_and,
      SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_sub,
      List.mem_append, List.not_mem_nil, or_false, false_or] at hk
      rcases hk with hk | hk | hk
      · exact hinvΔ.1 k hk
      · exact hVΔ.1 k hk
      · exact hLΔ.1 k hk
    · simp only [Q, SpecFormula.realLe_def, SpecFormula.freeVars_realEq,
      SpecFormula.freeVars_realLt, SpecFormula.freeVars_not, SpecFormula.freeVars_and,
      SpecRealTerm.freeVars_var, SpecRealTerm.freeVars_sub,
      List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | ((rfl | rfl) | hk) | (hk | rfl)
      · exact hinvΔ.2.1 k hk
      · exact Or.inl ⟨4, h4Δ, rfl⟩
      · exact Or.inl ⟨5, h5Δ, rfl⟩
      · exact hVΔ.2 k hk
      · exact hLΔ.2 k hk
      · exact Or.inl ⟨5, h5Δ, rfl⟩
    · simp only [Q, SpecFormula.realLe_def, SpecFormula.freeVars_realEq,
      SpecFormula.freeVars_realLt, SpecFormula.freeVars_not, SpecFormula.freeVars_and,
      List.mem_append,
        List.not_mem_nil, or_false] at hk
      exact hinvΔ.2.2 k hk
  let Ptilde : SpecFormula ExtSig.ofUnaryReal :=
    .and (transTerm (hasType_trisectionB1 hp ha hb) .tt)
      (.and inv (.and (.realEq trisectionV (.var (arrSlot 4 0)))
        (.realEq trisectionL (.var (arrSlot 5 0)))))
  -- Helper: evaluate `Q` at a state updated on `a` or `b` yields `assignPreFormula`
  have hassign_of_pure : ∀ {x : Var} {t : Term ExtSig.ofUnaryReal}
      (ht : HasType Δ t .real) (hx : Δ.lookup x = some .real) (σ : State Δ) (r : ℝ),
      evalTerm I t ht σ = PlotkinFlat.pure r →
      Q.eval I (σ.setVar hx r).toSpecEnv →
      (assignPreFormula x ht Q).eval I σ.toSpecEnv := by
    intro x t ht hx σ r hev hQpost
    set bslot := max (ctxSpecBound Δ) Q.allVarBound
    have hb_ctx : ctxSpecBound Δ ≤ bslot := le_max_left _ _
    have hb_Q : Q.allVarBound ≤ bslot := le_max_right _ _
    have hag0 := envAgreesWithState_toSpecEnv σ
    simp only [assignPreFormula_def, SpecFormula.eval_and, eval_existsValBlock, eval_forallValBlock,
      SpecFormula.eval_imp]
    have htr : ∀ v : ℝ, (transTerm ht (freshValTerm bslot .real).1).eval I
        (σ.toSpecEnv.setValBlock (τ := .real) bslot v) ↔ v = r := fun v ↦ by
      rw [transTerm_eval_iff I ht _
          (envAgreesWithState_setValBlock_fresh (base := bslot) (τ := .real) hag0 hb_ctx v),
        eval_freshValTerm_setValBlock σ.toSpecEnv bslot .real v, hev]
      simp [PlotkinFlat.mem_pure_iff]
    refine ⟨⟨r, (htr r).mpr rfl⟩, fun v hv ↦ ?_⟩
    have hvr : v = r := (htr v).mp hv
    subst hvr
    rw [eval_renameVal I hb_Q σ.toSpecEnv v]
    exact (SpecFormula.eval_congr_envAgrees I hQ_ctx
      (envAgreesWithState_toSpecEnv (σ.setVar hx v))
      (envAgreesWithState_setVar hag0 hx v)).mp hQpost
  -- Arithmetic step helper: `b - a > 2^{p-1}` implies `(2/3)(b - a)` shrinks by `> 2^{p-3}`
  have hvar_dec : ∀ {p : ℤ} {a b : ℝ}, iota (p - 1) < b - a →
      (2 * b / 3 + a / 3) - a - iota (p - 1) ≤ (b - a - iota (p - 1)) - iota (p - 3) ∧
      b - (b / 3 + 2 * a / 3) - iota (p - 1) ≤ (b - a - iota (p - 1)) - iota (p - 3) := by
    intro p a b hgt
    have h4 : iota (p - 1) = 4 * iota (p - 3) := by
      have h1 : iota (p - 1) = iota ((p - 3) + 2) := by congr 1; omega
      rw [h1, iota_add]; norm_num [iota_def]; ring
    have hpos3 : 0 < iota (p - 3) := iota_pos (p - 3)
    constructor <;> linarith
  -- Restriction helper from `Δ` to `Γ`
  have hextΔ : ∃ R, Δ = Γ ++ R := ⟨[(4, Ty.real), (5, Ty.real)], by simp [Δ, List.append_assoc]⟩
  -- Branch `S₂`: `b := 2*b/3 + a/3`
  have hS2_deriv : HoareDeriv I (.and Ptilde (transTerm (hasType_trisectionB2 haΔ hbΔ) .tt))
      trisectionS2 (.assign (hasType_midLeft haΔ hbΔ) hbΔ) Q := by
    refine .conseq (fun σ hpre ↦ ?_) (fun _ h ↦ h)
      (.assign (hasType_midLeft haΔ hbΔ) hbΔ Q hQ_ctx)
    simp only [Ptilde, inv, I, SpecFormula.eval_and, eval_trisectionInv, SpecFormula.eval_realEq,
      SpecRealTerm.eval_var] at hpre
    obtain ⟨⟨hb1_tt, ⟨⟨hpp', huniq⟩, hex⟩, hVeq, hLeq⟩, hb2_tt⟩ := hpre
    have hagΔ := envAgreesWithState_toSpecEnv σ
    have hagΓ : EnvAgreesWithState (State.restrictEq hextΔ σ) σ.toSpecEnv :=
      envAgreesWithState_restrictEq hextΔ hagΔ
    rw [transTerm_eval_iff (trisectionInterp f) (hasType_trisectionB1 hp ha hb) .tt hagΓ] at hb1_tt
    have hgt : iota (σ.getVar hpΔ - 1) < σ.getVar hbΔ - σ.getVar haΔ := by
      have h := ((eval_b1_props f (hp := hp) (ha := ha) (hb := hb)
        (State.restrictEq hextΔ σ)).2.2.1).mp hb1_tt.2
      rwa [State.restrictEq_getVar hextΔ σ hp hpΔ, State.restrictEq_getVar hextΔ σ ha haΔ,
        State.restrictEq_getVar hextΔ σ hb hbΔ] at h
    have huniq_st : uniq f (σ.getVar haΔ) (σ.getVar hbΔ) := by
      rwa [hagΔ.2.2.1 haΔ, hagΔ.2.2.1 hbΔ] at huniq
    rw [transTerm_eval_iff (trisectionInterp f) (hasType_trisectionB2 haΔ hbΔ) .tt hagΔ] at hb2_tt
    have hsign2 : f (σ.getVar haΔ) * f (2 * σ.getVar hbΔ / 3 + σ.getVar haΔ / 3) < 0 :=
      ((eval_b2_props f (ha := haΔ) (hb := hbΔ) σ huniq_st).2.2.1).mp hb2_tt.2
    refine hassign_of_pure (hasType_midLeft haΔ hbΔ) hbΔ σ
      (2 * σ.getVar hbΔ / 3 + σ.getVar haΔ / 3) (eval_midLeft f σ) ?_
    set mL := 2 * σ.getVar hbΔ / 3 + σ.getVar haΔ / 3
    set σ' := σ.setVar hbΔ mL
    have hag' := envAgreesWithState_toSpecEnv σ'
    have hab : σ.getVar haΔ < σ.getVar hbΔ := uniq_lt huniq_st
    have hp_eq : σ'.getVar hpΔ = σ.getVar hpΔ := State.getVar_setVar_ne σ hbΔ hpΔ (by decide) mL
    have hp'_eq : σ'.getVar hp'Δ = σ.getVar hp'Δ := State.getVar_setVar_ne σ hbΔ hp'Δ (by decide) mL
    have ha_eq : σ'.getVar haΔ = σ.getVar haΔ := State.getVar_setVar_ne σ hbΔ haΔ (by decide) mL
    have hb_eq : σ'.getVar hbΔ = mL := State.getVar_setVar_self σ hbΔ mL
    have h4_eq : σ'.getVar h4Δ = σ.getVar h4Δ := State.getVar_setVar_ne σ hbΔ h4Δ (by decide) mL
    have h5_eq : σ'.getVar h5Δ = σ.getVar h5Δ := State.getVar_setVar_ne σ hbΔ h5Δ (by decide) mL
    have huniq' : uniq f (σ.getVar haΔ) mL :=
      uniq_refinement huniq_st le_rfl (by dsimp only [mL]; linarith) (by dsimp only [mL]; linarith)
        hsign2
    have hex' : extra.eval I σ'.toSpecEnv := by
      have hres_eq := restrictEq_setVar hnd hextΔ σ hb hbΔ mL
      have hex_res : extra.eval I (State.restrictEq hextΔ σ).toSpecEnv :=
        (SpecFormula.eval_congr_envAgrees I hex_ctx (envAgreesWithState_toSpecEnv _) hagΓ).mpr hex
      have hlt_res :
          (State.restrictEq hextΔ σ).getVar ha < (State.restrictEq hextΔ σ).getVar hb := by
        rwa [State.restrictEq_getVar hextΔ σ ha haΔ, State.restrictEq_getVar hextΔ σ hb hbΔ]
      have hmL_eq : 2 * (State.restrictEq hextΔ σ).getVar hb / 3 +
          (State.restrictEq hextΔ σ).getVar ha / 3 = mL := by
        rw [State.restrictEq_getVar hextΔ σ ha haΔ, State.restrictEq_getVar hextΔ σ hb hbΔ]
      have hex_upd := hex_left (State.restrictEq hextΔ σ) hex_res hlt_res
      rw [hmL_eq, ← hres_eq] at hex_upd
      exact (SpecFormula.eval_congr_envAgrees I hex_ctx (envAgreesWithState_toSpecEnv _)
        (envAgreesWithState_restrictEq hextΔ hag')).mp hex_upd
    simp only [Q, inv, I, SpecFormula.eval_and, eval_trisectionInv, SpecFormula.eval_realLe,
      SpecFormula.eval_realEq, trisectionV, trisectionL, SpecRealTerm.eval_sub,
      SpecRealTerm.eval_var, SpecRealTerm.eval_iota, SpecIntTerm.eval_sub, SpecIntTerm.eval_var,
      SpecIntTerm.eval_one, SpecIntTerm.eval_ofNat,
      hag'.1 hpΔ, hag'.1 hp'Δ, hag'.2.2.1 haΔ, hag'.2.2.1 hbΔ, hag'.2.2.1 h4Δ, hag'.2.2.1 h5Δ,
      hp_eq, hp'_eq, ha_eq, hb_eq, h4_eq, h5_eq]
    rw [hagΔ.1 hpΔ, hagΔ.1 hp'Δ] at hpp'
    simp only [trisectionV, trisectionL, SpecRealTerm.eval_sub, SpecRealTerm.eval_var,
      SpecRealTerm.eval_iota, SpecIntTerm.eval_sub, SpecIntTerm.eval_var, SpecIntTerm.eval_one,
      SpecIntTerm.eval_ofNat, hagΔ.1 hpΔ, hagΔ.2.2.1 haΔ,
      hagΔ.2.2.1 hbΔ,
      hagΔ.2.2.1 h4Δ, hagΔ.2.2.1 h5Δ] at hVeq hLeq
    refine ⟨⟨⟨hpp', huniq'⟩, hex'⟩, ?_, hLeq⟩
    rw [← hVeq, ← hLeq]
    exact (hvar_dec hgt).1
  -- Branch `S₃`: `a := b/3 + 2*a/3`
  have hS3_deriv : HoareDeriv I (.and Ptilde (transTerm (hasType_trisectionB2 haΔ hbΔ) .ff))
      trisectionS3 (.assign (hasType_midRight haΔ hbΔ) haΔ) Q := by
    refine .conseq (fun σ hpre ↦ ?_) (fun _ h ↦ h)
      (.assign (hasType_midRight haΔ hbΔ) haΔ Q hQ_ctx)
    simp only [Ptilde, inv, I, SpecFormula.eval_and, eval_trisectionInv, SpecFormula.eval_realEq,
      SpecRealTerm.eval_var] at hpre
    obtain ⟨⟨hb1_tt, ⟨⟨hpp', huniq⟩, hex⟩, hVeq, hLeq⟩, hb2_ff⟩ := hpre
    have hagΔ := envAgreesWithState_toSpecEnv σ
    have hagΓ : EnvAgreesWithState (State.restrictEq hextΔ σ) σ.toSpecEnv :=
      envAgreesWithState_restrictEq hextΔ hagΔ
    rw [transTerm_eval_iff (trisectionInterp f) (hasType_trisectionB1 hp ha hb) .tt hagΓ] at hb1_tt
    have hgt : iota (σ.getVar hpΔ - 1) < σ.getVar hbΔ - σ.getVar haΔ := by
      have h := ((eval_b1_props f (hp := hp) (ha := ha) (hb := hb)
        (State.restrictEq hextΔ σ)).2.2.1).mp hb1_tt.2
      rwa [State.restrictEq_getVar hextΔ σ hp hpΔ, State.restrictEq_getVar hextΔ σ ha haΔ,
        State.restrictEq_getVar hextΔ σ hb hbΔ] at h
    have huniq_st : uniq f (σ.getVar haΔ) (σ.getVar hbΔ) := by
      rwa [hagΔ.2.2.1 haΔ, hagΔ.2.2.1 hbΔ] at huniq
    rw [transTerm_eval_iff (trisectionInterp f) (hasType_trisectionB2 haΔ hbΔ) .ff hagΔ] at hb2_ff
    have hsign1 : f (σ.getVar hbΔ / 3 + 2 * σ.getVar haΔ / 3) * f (σ.getVar hbΔ) < 0 :=
      ((eval_b2_props f (ha := haΔ) (hb := hbΔ) σ huniq_st).2.2.2).mp hb2_ff.2
    refine hassign_of_pure (hasType_midRight haΔ hbΔ) haΔ σ
      (σ.getVar hbΔ / 3 + 2 * σ.getVar haΔ / 3) (eval_midRight f σ) ?_
    set mR := σ.getVar hbΔ / 3 + 2 * σ.getVar haΔ / 3
    set σ' := σ.setVar haΔ mR
    have hag' := envAgreesWithState_toSpecEnv σ'
    have hab : σ.getVar haΔ < σ.getVar hbΔ := uniq_lt huniq_st
    have hp_eq : σ'.getVar hpΔ = σ.getVar hpΔ := State.getVar_setVar_ne σ haΔ hpΔ (by decide) mR
    have hp'_eq : σ'.getVar hp'Δ = σ.getVar hp'Δ := State.getVar_setVar_ne σ haΔ hp'Δ (by decide) mR
    have ha_eq : σ'.getVar haΔ = mR := State.getVar_setVar_self σ haΔ mR
    have hb_eq : σ'.getVar hbΔ = σ.getVar hbΔ := State.getVar_setVar_ne σ haΔ hbΔ (by decide) mR
    have h4_eq : σ'.getVar h4Δ = σ.getVar h4Δ := State.getVar_setVar_ne σ haΔ h4Δ (by decide) mR
    have h5_eq : σ'.getVar h5Δ = σ.getVar h5Δ := State.getVar_setVar_ne σ haΔ h5Δ (by decide) mR
    have huniq' : uniq f mR (σ.getVar hbΔ) :=
      uniq_refinement huniq_st (by dsimp only [mR]; linarith) (by dsimp only [mR]; linarith)
        le_rfl hsign1
    have hex' : extra.eval I σ'.toSpecEnv := by
      have hres_eq := restrictEq_setVar hnd hextΔ σ ha haΔ mR
      have hex_res : extra.eval I (State.restrictEq hextΔ σ).toSpecEnv :=
        (SpecFormula.eval_congr_envAgrees I hex_ctx (envAgreesWithState_toSpecEnv _) hagΓ).mpr hex
      have hlt_res :
          (State.restrictEq hextΔ σ).getVar ha < (State.restrictEq hextΔ σ).getVar hb := by
        rwa [State.restrictEq_getVar hextΔ σ ha haΔ, State.restrictEq_getVar hextΔ σ hb hbΔ]
      have hmR_eq : (State.restrictEq hextΔ σ).getVar hb / 3 +
          2 * (State.restrictEq hextΔ σ).getVar ha / 3 = mR := by
        rw [State.restrictEq_getVar hextΔ σ ha haΔ, State.restrictEq_getVar hextΔ σ hb hbΔ]
      have hex_upd := hex_right (State.restrictEq hextΔ σ) hex_res hlt_res
      rw [hmR_eq, ← hres_eq] at hex_upd
      exact (SpecFormula.eval_congr_envAgrees I hex_ctx (envAgreesWithState_toSpecEnv _)
        (envAgreesWithState_restrictEq hextΔ hag')).mp hex_upd
    simp only [Q, inv, I, SpecFormula.eval_and, eval_trisectionInv, SpecFormula.eval_realLe,
      SpecFormula.eval_realEq, trisectionV, trisectionL, SpecRealTerm.eval_sub,
      SpecRealTerm.eval_var, SpecRealTerm.eval_iota, SpecIntTerm.eval_sub, SpecIntTerm.eval_var,
      SpecIntTerm.eval_one, SpecIntTerm.eval_ofNat,
      hag'.1 hpΔ, hag'.1 hp'Δ, hag'.2.2.1 haΔ, hag'.2.2.1 hbΔ, hag'.2.2.1 h4Δ, hag'.2.2.1 h5Δ,
      hp_eq, hp'_eq, ha_eq, hb_eq, h4_eq, h5_eq]
    rw [hagΔ.1 hpΔ, hagΔ.1 hp'Δ] at hpp'
    simp only [trisectionV, trisectionL, SpecRealTerm.eval_sub, SpecRealTerm.eval_var,
      SpecRealTerm.eval_iota, SpecIntTerm.eval_sub, SpecIntTerm.eval_var, SpecIntTerm.eval_one,
      SpecIntTerm.eval_ofNat, hagΔ.1 hpΔ, hagΔ.2.2.1 haΔ,
      hagΔ.2.2.1 hbΔ,
      hagΔ.2.2.1 h4Δ, hagΔ.2.2.1 h5Δ] at hVeq hLeq
    refine ⟨⟨⟨hpp', huniq'⟩, hex'⟩, ?_, hLeq⟩
    rw [← hVeq, ← hLeq]
    exact (hvar_dec hgt).2
  -- Combine `S₂`, `S₃` via `ite` and discharge `b₂` totality
  have hS1_deriv : HoareDeriv I Ptilde trisectionS1 (trisectionS1_wf haΔ hbΔ) Q := by
    refine .conseq (fun σ hpre ↦ ?_) (fun _ h ↦ h)
      (.ite (hasType_trisectionB2 haΔ hbΔ) hQ_ctx hS2_deriv hS3_deriv)
    refine ⟨hpre, ?_⟩
    simp only [Ptilde, inv, I, SpecFormula.eval_and, eval_trisectionInv, SpecFormula.eval_realEq,
      SpecRealTerm.eval_var] at hpre
    have hagΔ := envAgreesWithState_toSpecEnv σ
    have huniq_st : uniq f (σ.getVar haΔ) (σ.getVar hbΔ) := by
      have h := hpre.2.1.1.2; rwa [hagΔ.2.2.1 haΔ, hagΔ.2.2.1 hbΔ] at h
    obtain ⟨hnb, hnuu, htt, hff⟩ := eval_b2_props f (ha := haΔ) (hb := hbΔ) σ huniq_st
    simp only [SpecFormula.eval_and, SpecFormula.eval_or, SpecFormula.eval_not,
      transTerm_eval_iff I (hasType_trisectionB2 haΔ hbΔ) _ hagΔ, SpecValTerm.eval_kleene,
      SpecKleeneTerm.eval_tt, SpecKleeneTerm.eval_ff, SpecKleeneTerm.eval_uu]
    refine ⟨?_, fun ⟨_, huu⟩ ↦ hnuu huu⟩
    rcases trisection_sign_dichotomy huniq_st with h1 | h2
    · exact Or.inr ⟨hnb, hff.mpr h1⟩
    · exact Or.inl ⟨hnb, htt.mpr h2⟩
  -- Apply `whileLoop` rule with `V = b - a - 2^{p-1}` and `L = 2^{p-3}`
  have hwhile : HoareDeriv I inv trisectionCmd (trisectionCmd_wf_of hp ha hb)
      (.and inv (transTerm (hasType_trisectionB1 hp ha hb) .ff)) := by
    refine .whileLoop (hasType_trisectionB1 hp ha hb) (trisectionS1_wf ha hb)
      inv trisectionV trisectionL 4 5 h4 h5 (by decide) hinv_ctx hV_ctx hL_ctx
      (trisectionS1_wf haΔ hbΔ) hS1_deriv ?_ ?_ ?_
    · intro σ _
      simp only [trisectionL]
      exact iota_pos _
    · intro σ _
      have hag := envAgreesWithState_toSpecEnv σ
      obtain ⟨hnb, hnuu, htt, hff⟩ := eval_b1_props f (hp := hp) (ha := ha) (hb := hb) σ
      simp only [transTerm_eval_iff I (hasType_trisectionB1 hp ha hb) _ hag,
        SpecValTerm.eval_kleene,
        SpecKleeneTerm.eval_tt, SpecKleeneTerm.eval_ff, SpecKleeneTerm.eval_uu]
      refine ⟨?_, fun ⟨_, huu⟩ ↦ hnuu huu⟩
      by_cases hlt : σ.getVar hb - σ.getVar ha < iota (σ.getVar hp)
      · exact Or.inr ⟨hnb, hff.mpr hlt⟩
      · have hgt : iota (σ.getVar hp - 1) < σ.getVar hb - σ.getVar ha := by
          rw [iota_pred_eq_half]; have := iota_pos (σ.getVar hp); linarith
        exact Or.inl ⟨hnb, htt.mpr hgt⟩
    · intro σ _ hVle k hk
      have hag := envAgreesWithState_toSpecEnv σ
      obtain ⟨_, hnuu, htt, _⟩ := eval_b1_props f (hp := hp) (ha := ha) (hb := hb) σ
      rw [transTerm_eval_iff I (hasType_trisectionB1 hp ha hb) _ hag] at hk
      simp only [SpecValTerm.eval_kleene,
        SpecKleeneTerm.eval_ofKleene] at hk
      simp only [trisectionV, SpecRealTerm.eval_sub,
        SpecRealTerm.eval_var, SpecRealTerm.eval_iota, SpecIntTerm.eval_var, SpecIntTerm.eval_sub,
        SpecIntTerm.eval_one, hag.1 hp, hag.2.2.1 ha, hag.2.2.1 hb] at hVle
      cases k with
      | ff => rfl
      | uu => exact absurd hk.2 hnuu
      | tt => exact absurd (htt.mp hk.2) (not_lt.mpr (by linarith))
  -- Weaken postcondition `inv ∧ transTerm b1 .ff` to `trisectionPost ∧ extra`
  refine .conseq (fun _ h ↦ h) (fun σ hpost ↦ ?_) hwhile
  simp only [inv, SpecFormula.eval_and, eval_trisectionInv, eval_trisectionPost] at hpost ⊢
  obtain ⟨⟨⟨hpp', huniq⟩, hex⟩, hb1_ff⟩ := hpost
  have hag := envAgreesWithState_toSpecEnv σ
  rw [transTerm_eval_iff I (hasType_trisectionB1 hp ha hb) .ff hag] at hb1_ff
  have hlt : σ.getVar hb - σ.getVar ha < iota (σ.getVar hp) :=
    ((eval_b1_props f (hp := hp) (ha := ha) (hb := hb) σ).2.2.2).mp hb1_ff.2
  rw [hag.1 hp, hag.1 hp'] at hpp'
  rw [hag.2.2.1 ha, hag.2.2.1 hb] at huniq ⊢
  rw [hag.1 hp']
  obtain ⟨_, _, z, ⟨haz, hzb, hfz⟩, hz_uniq⟩ := huniq
  refine ⟨⟨z, ⟨hfz, haz, hzb, ?_⟩, fun y ⟨hfy, hay, hyb, _⟩ ↦ hz_uniq y ⟨hay, hyb, hfy⟩⟩, hex⟩
  rw [← hpp', abs_of_neg (sub_neg.mpr haz)]
  linarith

/-- **Section 7 Hoare Derivation** (`lmcs_final.tex` lines 2979–3049): full syntactic `HoareDeriv`
derivation of Algorithm 9 (`Trisection`) on `Γ = (p, a, b, p')` using Figure 3 inference rules. -/
theorem trisection_hoare_deriv (f : ℝ → ℝ) :
    HoareDeriv (trisectionInterp f) trisectionInv trisectionCmd trisectionCmd_wf
      trisectionPost := by
  have htop_ctx : (SpecFormula.intEq (sig := ExtSig.ofUnaryReal) .zero .zero).VarsInCtx
      trisectionCtx :=
    ⟨fun _ h ↦ by simp [SpecFormula.freeVars_intEq,
      SpecIntTerm.freeVars_zero] at h,
      fun _ h ↦ by simp [SpecFormula.freeVars_intEq,
        SpecIntTerm.freeVars_zero] at h,
      fun _ h ↦ by simp [SpecFormula.freeVars_intEq] at h⟩
  have hnd : trisectionCtx.NoDup := by simp [Ctx.NoDup_def, Ctx.dom_def]
  have hd := trisection_hoare_deriv_param f hnd (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.intEq .zero .zero) htop_ctx
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact .conseq
    (fun σ h ↦ by simp only [SpecFormula.eval_and, SpecFormula.eval_intEq]; exact ⟨h, trivial⟩)
    (fun _ h ↦ by simp only [SpecFormula.eval_and] at h; exact h.1) hd

/-- **Section 7 Hoare Validity** (`lmcs_final.tex` line 2979): deduced immediately from
`trisection_hoare_deriv` via **Theorem 6.11** (`hoare_sound`). -/
theorem trisection_hoare_valid (f : ℝ → ℝ) :
    HoareValid (trisectionInterp f) trisectionInv trisectionCmd trisectionCmd_wf trisectionPost :=
  hoare_sound (trisectionInterp f) (trisection_hoare_deriv f)

end TrisectionDerivation

/-! ### 5. Realizability of Unique Continuous Roots and Concrete `√10` Witness -/

section TrisectionRealizability

/-- **Algorithm 9 (`Trisection`) Realizability**: on any continuous `f : ℝ → ℝ` and arbitrary
interval `[a, b]` isolating a unique root `z ∈ (a, b)` with a sign change (`uniq f a b`),
`trisectionProg` terminates and denotes `.val z`. -/
theorem trisection_realizes_root {f : ℝ → ℝ} {a b z : ℝ}
    (huniq : uniq f a b) (hz : a < z ∧ z < b ∧ f z = 0) :
    denoteRealProg (trisectionInterp f) trisectionProg trisectionProg_wellTyped (a, b, ()) =
      .val z := by
  let Γext : Ctx := trisectionCtx ++ [(6, Ty.real)] ++ [(7, Ty.real)]
  let boundF : SpecFormula ExtSig.ofUnaryReal :=
    .and (.realLe (.var (arrSlot 6 0)) (.var (arrSlot 1 0)))
      (.realLe (.var (arrSlot 2 0)) (.var (arrSlot 7 0)))
  have hbound_ctx : boundF.VarsInCtx Γext := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · simp [boundF, SpecFormula.realLe_def, SpecFormula.freeVars_realLt, SpecFormula.freeVars_not,
      SpecFormula.freeVars_and,
      SpecRealTerm.freeVars_var] at hk
    · simp only [boundF, SpecFormula.realLe_def, SpecFormula.freeVars_realLt,
      SpecFormula.freeVars_not, SpecFormula.freeVars_and,
      SpecRealTerm.freeVars_var, List.mem_append, List.mem_singleton] at hk
      rcases hk with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl ⟨1, by decide, rfl⟩
      · exact Or.inl ⟨6, by decide, rfl⟩
      · exact Or.inl ⟨7, by decide, rfl⟩
      · exact Or.inl ⟨2, by decide, rfl⟩
    · simp [boundF, SpecFormula.realLe_def, SpecFormula.freeVars_realLt, SpecFormula.freeVars_not,
      SpecFormula.freeVars_and] at hk
  have hnd_ext : Γext.NoDup := by simp [Γext, Ctx.NoDup_def, Ctx.dom_def]
  have hd_ext := trisection_hoare_deriv_param f hnd_ext (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) boundF hbound_ctx
    (fun σ hex hlt ↦ by
      have hag := envAgreesWithState_toSpecEnv σ
      have hag' := envAgreesWithState_toSpecEnv
        (σ.setVar (by decide : Γext.lookup 2 = some .real)
          (2 * σ.getVar (by decide : Γext.lookup 2 = some .real) / 3 +
            σ.getVar (by decide : Γext.lookup 1 = some .real) / 3))
      simp only [boundF, SpecFormula.eval_and, SpecFormula.eval_realLe, SpecRealTerm.eval_var,
        hag.2.2.1 (by decide : Γext.lookup 6 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 1 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 2 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 7 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 6 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 1 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 2 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 7 = some .real),
        State.getVar_setVar_self,
        State.getVar_setVar_ne _ (by decide : Γext.lookup 2 = some .real)
          (by decide : Γext.lookup 6 = some .real) (by decide),
        State.getVar_setVar_ne _ (by decide : Γext.lookup 2 = some .real)
          (by decide : Γext.lookup 1 = some .real) (by decide),
        State.getVar_setVar_ne _ (by decide : Γext.lookup 2 = some .real)
          (by decide : Γext.lookup 7 = some .real) (by decide)] at hex ⊢
      exact ⟨hex.1, by linarith⟩)
    (fun σ hex hlt ↦ by
      have hag := envAgreesWithState_toSpecEnv σ
      have hag' := envAgreesWithState_toSpecEnv
        (σ.setVar (by decide : Γext.lookup 1 = some .real)
          (σ.getVar (by decide : Γext.lookup 2 = some .real) / 3 +
            2 * σ.getVar (by decide : Γext.lookup 1 = some .real) / 3))
      simp only [boundF, SpecFormula.eval_and, SpecFormula.eval_realLe, SpecRealTerm.eval_var,
        hag.2.2.1 (by decide : Γext.lookup 6 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 1 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 2 = some .real),
        hag.2.2.1 (by decide : Γext.lookup 7 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 6 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 1 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 2 = some .real),
        hag'.2.2.1 (by decide : Γext.lookup 7 = some .real),
        State.getVar_setVar_self,
        State.getVar_setVar_ne _ (by decide : Γext.lookup 1 = some .real)
          (by decide : Γext.lookup 6 = some .real) (by decide),
        State.getVar_setVar_ne _ (by decide : Γext.lookup 1 = some .real)
          (by decide : Γext.lookup 2 = some .real) (by decide),
        State.getVar_setVar_ne _ (by decide : Γext.lookup 1 = some .real)
          (by decide : Γext.lookup 7 = some .real) (by decide)] at hex ⊢
      exact ⟨by linarith, hex.2⟩)
  have hval_ext := hoare_sound (trisectionInterp f) hd_ext
  refine denoteRealProg_eq_val_of_step (trisectionInterp f) trisectionProg
    trisectionProg_wellTyped (a, b, ()) z fun p ↦ ?_
  let σ₀ : State trisectionProgCtx := stateOfPrecTuple 0 [(1, .real), (2, .real)] (p, (a, b, ()))
  have hσ₀_p : σ₀.getVar (by decide : trisectionProgCtx.lookup 0 = some .int) = p := rfl
  have hσ₀_a : σ₀.getVar (by decide : trisectionProgCtx.lookup 1 = some .real) = a := rfl
  have hσ₀_b : σ₀.getVar (by decide : trisectionProgCtx.lookup 2 = some .real) = b := rfl
  let σ_ext : State Γext :=
    (((σ₀.extend 3 (τ := .int) p).extend 6 (τ := .real) a).extend 7 (τ := .real) b)
  have hsub : CtxSub trisectionProgCtx Γext := fun {x τ} hx ↦ by
    have heq : Γext = trisectionProgCtx ++ [(3, .int), (6, .real), (7, .real)] := rfl
    rw [heq]; exact Ctx.lookup_append_left hx
  have hext_eq : ∃ R, Γext = trisectionProgCtx ++ R :=
    ⟨[(3, .int), (6, .real), (7, .real)], rfl⟩
  have hres0 : State.restrictEq hext_eq σ_ext = σ₀ := by
    have hcast : ∀ {A B : Type} (h : A = B) (u : A), (h ▸ u : B) ≍ u :=
      fun h _ ↦ by subst h; rfl
    funext i
    dsimp only [State.restrictEq_apply, σ_ext, State.extend_apply]
    have h1 : i.val < (trisectionProgCtx ++ [(3, Ty.int)] ++ [(6, Ty.real)]).length := by
      have hi := i.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
      omega
    have h2 : i.val < (trisectionProgCtx ++ [(3, Ty.int)]).length := by
      have hi := i.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
      omega
    rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left i.isLt]
    exact eq_of_heq ((hcast _ _).trans ((hcast _ _).trans ((hcast _ _).trans (hcast _ _))))
  have hagree : StatesAgreeOn hsub σ₀ σ_ext := fun hx ↦ by
    rw [← hres0, State.restrictEq_getVar hext_eq σ_ext hx]
  have hrel := evalCmd_rel_of_ctxSub (trisectionInterp f)
    (trisectionCmd_wf_of (Γ := trisectionProgCtx) (by decide) (by decide) (by decide))
    (trisectionCmd_wf_of (Γ := Γext) (by decide) (by decide) (by decide))
    hsub hagree
  have hσe_p : σ_ext.getVar (by decide : Γext.lookup 0 = some .int) = p :=
    (hagree (by decide : trisectionProgCtx.lookup 0 = some .int)).trans hσ₀_p
  have hσe_a : σ_ext.getVar (by decide : Γext.lookup 1 = some .real) = a :=
    (hagree (by decide : trisectionProgCtx.lookup 1 = some .real)).trans hσ₀_a
  have hσe_b : σ_ext.getVar (by decide : Γext.lookup 2 = some .real) = b :=
    (hagree (by decide : trisectionProgCtx.lookup 2 = some .real)).trans hσ₀_b
  have hσe_p' : σ_ext.getVar (by decide : Γext.lookup 3 = some .int) = p := by
    have h1 := State.getVar_extend_left (x := 7)
      ((σ₀.extend 3 (τ := .int) p).extend 6 (τ := .real) a)
      (by decide : (trisectionCtx ++ [(6, Ty.real)]).lookup 3 = some .int) (τ := .real) b
    have h2 := State.getVar_extend_left (x := 6) (σ₀.extend 3 (τ := .int) p)
      (by decide : trisectionCtx.lookup 3 = some .int) (τ := .real) a
    have h3 := State.getVar_extend_self σ₀ (by decide : 3 ∉ trisectionProgCtx.dom) (τ := .int) p
    exact h1.trans (h2.trans h3)
  have hσe_6 : σ_ext.getVar (by decide : Γext.lookup 6 = some .real) = a := by
    have h1 := State.getVar_extend_left (x := 7)
      ((σ₀.extend 3 (τ := .int) p).extend 6 (τ := .real) a)
      (by decide : (trisectionCtx ++ [(6, Ty.real)]).lookup 6 = some .real) (τ := .real) b
    have h2 := State.getVar_extend_self (σ₀.extend 3 (τ := .int) p)
      (by decide : 6 ∉ trisectionCtx.dom) (τ := .real) a
    exact h1.trans h2
  have hσe_7 : σ_ext.getVar (by decide : Γext.lookup 7 = some .real) = b :=
    State.getVar_extend_self _ (by decide : 7 ∉ (trisectionCtx ++ [(6, Ty.real)]).dom)
      (τ := .real) b
  have hpre_ext : (SpecFormula.and trisectionInv boundF).eval (trisectionInterp f)
      σ_ext.toSpecEnv := by
    have hag := envAgreesWithState_toSpecEnv σ_ext
    simp only [SpecFormula.eval_and, eval_trisectionInv, boundF, SpecFormula.eval_realLe,
      SpecRealTerm.eval_var,
      hag.1 (by decide : Γext.lookup 0 = some .int),
      hag.1 (by decide : Γext.lookup 3 = some .int),
      hag.2.2.1 (by decide : Γext.lookup 1 = some .real),
      hag.2.2.1 (by decide : Γext.lookup 2 = some .real),
      hag.2.2.1 (by decide : Γext.lookup 6 = some .real),
      hag.2.2.1 (by decide : Γext.lookup 7 = some .real),
      hσe_p, hσe_p', hσe_a, hσe_b, hσe_6, hσe_7]
    exact ⟨⟨trivial, huniq⟩, le_rfl, le_rfl⟩
  obtain ⟨hnb_ext, hpost_ext⟩ := hval_ext σ_ext hpre_ext
  have hnb_prog : Flat.bot ∉ evalCmd (trisectionInterp f) trisectionCmd
      (trisectionCmd_wf_of (Γ := trisectionProgCtx) (by decide) (by decide) (by decide)) σ₀ :=
    fun h ↦ hnb_ext (hrel.1.mp h)
  have hstep_eq := evalRealProgStep_eq (trisectionInterp f) trisectionProg trisectionProg_wellTyped
    (Γ' := trisectionProgCtx)
    (trisectionCmd_wf_of (Γ := trisectionProgCtx) (by decide) (by decide) (by decide))
    (.var (by decide : trisectionProgCtx.lookup 1 = some .real)) (p, (a, b, ()))
  rw [hstep_eq]
  dsimp only [trisectionProg]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [PlotkinFlat.bot_mem_ext_iff]; push Not
    refine ⟨hnb_prog, fun δ _ ↦ ?_⟩
    rw [evalTerm_var (trisectionInterp f) (by decide : trisectionProgCtx.lookup 1 = some .real) δ]
    simp [PlotkinFlat.mem_pure_iff]
  · rw [PlotkinFlat.val_mem_ext_iff] at hr
    obtain ⟨δ, hδ, hmem⟩ := hr
    rw [evalTerm_var (trisectionInterp f) (by decide : trisectionProgCtx.lookup 1 = some .real) δ,
      PlotkinFlat.mem_pure_iff, Flat.val.injEq] at hmem
    subst hmem
    obtain ⟨δ_ext, hδ_ext, hag_δ, hfr_δ⟩ := hrel.2.1 δ hδ
    have hpost := hpost_ext δ_ext hδ_ext
    have hag_de := envAgreesWithState_toSpecEnv δ_ext
    simp only [SpecFormula.eval_and, eval_trisectionPost, boundF, SpecFormula.eval_realLe,
      SpecRealTerm.eval_var,
      hag_de.1 (by decide : Γext.lookup 3 = some .int),
      hag_de.2.2.1 (by decide : Γext.lookup 1 = some .real),
      hag_de.2.2.1 (by decide : Γext.lookup 2 = some .real),
      hag_de.2.2.1 (by decide : Γext.lookup 6 = some .real),
      hag_de.2.2.1 (by decide : Γext.lookup 7 = some .real)] at hpost
    obtain ⟨⟨z', ⟨hfz', haz', hz'b, hdist⟩, _⟩, ha_ge, hb_le⟩ := hpost
    have hp'_eq : δ_ext.getVar (by decide : Γext.lookup 3 = some .int) = p :=
      (hfr_δ 3 .int (by decide) (by decide)).trans hσe_p'
    have h6_eq : δ_ext.getVar (by decide : Γext.lookup 6 = some .real) = a :=
      (hfr_δ 6 .real (by decide) (by decide)).trans hσe_6
    have h7_eq : δ_ext.getVar (by decide : Γext.lookup 7 = some .real) = b :=
      (hfr_δ 7 .real (by decide) (by decide)).trans hσe_7
    have ha_eq : δ_ext.getVar (by decide : Γext.lookup 1 = some .real) =
        δ.getVar (by decide : trisectionProgCtx.lookup 1 = some .real) :=
      hag_δ (by decide : trisectionProgCtx.lookup 1 = some .real)
    rw [h6_eq] at ha_ge; rw [h7_eq] at hb_le; rw [hp'_eq, ha_eq] at hdist
    obtain ⟨_, _, z₀, _, hz₀_uniq⟩ := huniq
    have hz'_eq : z' = z :=
      (hz₀_uniq z' ⟨lt_of_le_of_lt ha_ge haz', lt_of_lt_of_le hz'b hb_le, hfz'⟩).trans
        (hz₀_uniq z hz).symm
    rw [hz'_eq, iota_def] at hdist
    exact hdist

/-- Concrete non-trivial witness on `[2, 4]` (outside `[0, 1]`): `trisectionProg` applied to
`f(x) = x^2 - 10` on `[2, 4]` denotes `.val (Real.sqrt 10)`. -/
theorem trisection_sqrt_ten_witness :
    denoteRealProg (trisectionInterp fun x ↦ x ^ 2 - 10) trisectionProg
      trisectionProg_wellTyped ((2 : ℝ), (4 : ℝ), PUnit.unit) = .val (Real.sqrt 10) := by
  have hsq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h2lt : (2 : ℝ) < Real.sqrt 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt4 : Real.sqrt 10 < 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine trisection_realizes_root (f := fun x ↦ x ^ 2 - 10) (a := 2) (b := 4)
    (z := Real.sqrt 10) ?_ ⟨h2lt, hlt4, by linarith⟩
  refine ⟨(continuous_pow 2 |>.sub continuous_const).continuousOn, by norm_num,
    Real.sqrt 10, ⟨h2lt, hlt4, by linarith⟩, fun y ⟨hy2, _, hfy⟩ ↦ ?_⟩
  have hy_sq : y ^ 2 = (Real.sqrt 10) ^ 2 := by linarith
  have hy_pos : 0 ≤ y := by linarith
  have hs_pos : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  nlinarith

end TrisectionRealizability

end Papers.arxiv_1608_05787
