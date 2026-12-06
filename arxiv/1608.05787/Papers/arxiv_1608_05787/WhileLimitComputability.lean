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

public import Papers.arxiv_1608_05787.PowerdomainComputability

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computability of `while` Fixed Points (`Proposition 4.5`) and Exact Real Limits

Formalizes **Proposition 4.5** (`p:loop`, uniform prefix-monotone word-machine combinator
`whileWordMachine` realizing `PlotkinFlat.whileLfp`) and the limit computability operator
`realLimitFlat` (`Definition 4.7` & **Theorem 4.8**) of `arXiv:1608.05787v10` (`lmcs_final.tex`).

## Main declarations

- `Papers.arxiv_1608_05787.whileLoopFuel`, `whileWordMachine`,
  `whileWordMachine_realizes_whileLfp`, `isComputablePlotkin_whileLfp` (**Proposition 4.5**).
- `Papers.arxiv_1608_05787.realLimitFlat`, `realLimitFlat_eq_val_iff`,
  `isComputablePartial_realLimitFlat`.
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 4. Proposition 4.5: Uniform Computability of `whileLfp` (`p:loop`) -/
/-- Bounded-iteration word-machine combinator executing at most `n` loop iterations using word
machines `φ_b` (guard) and `φ_S` (body). -/
def whileLoopFuel (φb φS : List ℕ → List ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, cur =>
    match firstNonZeroInt (φb cur) with
    | none => []
    | some v =>
      if v = 1 then whileLoopFuel φb φS n (φS cur)
      else if v = -1 then cur
      else []

/-- Uniform prefix-monotone word-machine combinator realizing `PlotkinFlat.whileLfp b S`
(`Proposition 4.5`). -/
def whileWordMachine (φb φS : List ℕ → List ℕ) (w : List ℕ) : List ℕ :=
  whileLoopFuel φb φS w.length w

theorem whileLoopFuel_isPrefixMonotone {φb φS : List ℕ → List ℕ}
    (hb : IsPrefixMonotone φb) (hS : IsPrefixMonotone φS) (n : ℕ) :
    IsPrefixMonotone (whileLoopFuel φb φS n) := by
  induction n with
  | zero => exact isPrefixMonotone_iff.mpr fun _ _ _ ↦ List.nil_prefix
  | succ n ih =>
    refine isPrefixMonotone_iff.mpr fun u v huv ↦ ?_
    dsimp only [whileLoopFuel]
    cases hfnz : firstNonZeroInt (φb u) with
    | none => exact List.nil_prefix
    | some z =>
      rw [firstNonZeroInt_prefix (isPrefixMonotone_iff.mp hb huv) hfnz]
      dsimp only
      split_ifs
      · exact isPrefixMonotone_iff.mp ih (isPrefixMonotone_iff.mp hS huv)
      · exact huv
      · exact List.nil_prefix

theorem whileLoopFuel_mono_fuel {φb φS : List ℕ → List ℕ} {n m : ℕ} (hnm : n ≤ m) (cur : List ℕ) :
    whileLoopFuel φb φS n cur <+: whileLoopFuel φb φS m cur := by
  induction n generalizing m cur with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      dsimp only [whileLoopFuel]
      cases firstNonZeroInt (φb cur) with
      | none => exact List.nil_prefix
      | some z =>
        dsimp only
        split_ifs
        · exact ih (Nat.le_of_succ_le_succ hnm) (φS cur)
        · exact List.prefix_refl _
        · exact List.nil_prefix

theorem whileWordMachine_isPrefixMonotone {φb φS : List ℕ → List ℕ}
    (hb : IsPrefixMonotone φb) (hS : IsPrefixMonotone φS) :
    IsPrefixMonotone (whileWordMachine φb φS) := isPrefixMonotone_iff.mpr fun u v huv ↦
  (whileLoopFuel_mono_fuel huv.length_le u).trans
    (isPrefixMonotone_iff.mp (whileLoopFuel_isPrefixMonotone hb hS v.length) huv)

/-- Iterative bottom-up evaluation of `whileLoopFuel φb φS n w` for direct computability. -/
private def whileLoopState (φb φS : List ℕ → List ℕ) (w : List ℕ) (n : ℕ) :
    Option (List ℕ) × List ℕ :=
  Nat.rec (motive := fun _ ↦ Option (List ℕ) × List ℕ) (none, w)
    (fun _ st ↦
      match st.1 with
      | some out => (some out, st.2)
      | none =>
        match firstNonZeroInt (φb st.2) with
        | none => (some [], st.2)
        | some v =>
          if v = 1 then (none, φS st.2)
          else if v = -1 then (some st.2, st.2)
          else (some [], st.2))
    n

private lemma whileLoopState_eq (φb φS : List ℕ → List ℕ) (n : ℕ) (w : List ℕ) :
    (whileLoopState φb φS w n).1.getD [] = whileLoopFuel φb φS n w := by
  let stepFn : Option (List ℕ) × List ℕ → Option (List ℕ) × List ℕ := fun s ↦
    match s.1 with
    | some out => (some out, s.2)
    | none =>
      match firstNonZeroInt (φb s.2) with
      | none => (some [], s.2)
      | some v =>
        if v = 1 then (none, φS s.2)
        else if v = -1 then (some s.2, s.2)
        else (some [], s.2)
  have hstep : ∀ k (st : Option (List ℕ) × List ℕ),
      (Nat.rec (motive := fun _ ↦ Option (List ℕ) × List ℕ) st (fun _ s ↦ stepFn s) k).1.getD [] =
      match st.1 with
      | some out => out
      | none => whileLoopFuel φb φS k st.2 := by
    intro k
    induction k with
    | zero => intro st; cases st.1 <;> rfl
    | succ k ih =>
      intro st
      have hrec : ∀ (m : ℕ) x,
          Nat.rec (motive := fun _ ↦ Option (List ℕ) × List ℕ) x (fun _ s ↦ stepFn s) (m + 1) =
            Nat.rec (motive := fun _ ↦ Option (List ℕ) × List ℕ) (stepFn x)
              (fun _ s ↦ stepFn s) m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm => intro x; exact congrArg stepFn (ihm x)
      rw [hrec k st, ih]
      cases h1 : st.1 with
      | some out => simp [stepFn, h1]
      | none =>
        cases hfnz : firstNonZeroInt (φb st.2) with
        | none => simp [stepFn, h1, hfnz, whileLoopFuel]
        | some v =>
          simp only [stepFn, h1, hfnz, whileLoopFuel]
          split_ifs <;> rfl
  exact hstep n (none, w)

theorem whileWordMachine_computable {φb φS : List ℕ → List ℕ}
    (hb : Computable φb) (hS : Computable φS) :
    Computable (whileWordMachine φb φS) := by
  let S := Option (List ℕ) × List ℕ
  have hstep : Computable fun q : List ℕ × (ℕ × S) ↦
      match q.2.2.1 with
      | some out => (some out, q.2.2.2)
      | none =>
        match firstNonZeroInt (φb q.2.2.2) with
        | none => (some ([] : List ℕ), q.2.2.2)
        | some v =>
          if v = 1 then (none, φS q.2.2.2)
          else if v = -1 then (some q.2.2.2, q.2.2.2)
          else (some ([] : List ℕ), q.2.2.2) := by
    have hcur : Computable fun q : List ℕ × (ℕ × S) ↦ q.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hfnz : Computable fun q : List ℕ × (ℕ × S) ↦ firstNonZeroInt (φb q.2.2.2) :=
      computable_firstNonZeroInt.comp (hb.comp hcur)
    have hinner : Computable fun r : (List ℕ × (ℕ × S)) × ℤ ↦
        if r.2 = 1 then (none, φS r.1.2.2.2)
        else if r.2 = -1 then (some r.1.2.2.2, r.1.2.2.2)
        else (some ([] : List ℕ), r.1.2.2.2) := by
      have h1 : ComputablePred fun r : (List ℕ × (ℕ × S)) × ℤ ↦ r.2 = 1 :=
        Computable.computablePred
          (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (1 : ℤ)))
      have hm1 : ComputablePred fun r : (List ℕ × (ℕ × S)) × ℤ ↦ r.2 = -1 :=
        Computable.computablePred
          (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (-1 : ℤ)))
      have hcur' : Computable fun r : (List ℕ × (ℕ × S)) × ℤ ↦ r.1.2.2.2 :=
        hcur.comp Computable.fst
      exact computable_ite h1
        ((Computable.const (none : Option (List ℕ))).pair (hS.comp hcur'))
        (computable_ite hm1
          ((Computable.option_some.comp hcur').pair hcur')
          ((Computable.const (some ([] : List ℕ))).pair hcur'))
    have hnone_br : Computable fun q : List ℕ × (ℕ × S) ↦
        match firstNonZeroInt (φb q.2.2.2) with
        | none => (some ([] : List ℕ), q.2.2.2)
        | some v =>
          if v = 1 then (none, φS q.2.2.2)
          else if v = -1 then (some q.2.2.2, q.2.2.2)
          else (some ([] : List ℕ), q.2.2.2) := by
      refine (Computable.option_casesOn hfnz
        ((Computable.const (some ([] : List ℕ))).pair hcur) hinner.to₂).of_eq fun q ↦ ?_
      cases firstNonZeroInt (φb q.2.2.2) <;> rfl
    refine (Computable.option_casesOn
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      hnone_br
      ((Computable.option_some.comp Computable.snd).pair
        (hcur.comp Computable.fst)).to₂).of_eq fun q ↦ ?_
    cases q.2.2.1 <;> rfl
  have hrec : Computable fun w : List ℕ ↦ whileLoopState φb φS w w.length :=
    Computable.nat_rec Computable.list_length
      ((Computable.const (none : Option (List ℕ))).pair Computable.id) hstep.to₂
  have hgetD : Computable fun w : List ℕ ↦ (whileLoopState φb φS w w.length).1.getD [] := by
    refine (Computable.option_casesOn (Computable.fst.comp hrec) (Computable.const [])
      Computable.snd.to₂).of_eq fun w ↦ ?_
    cases (whileLoopState φb φS w w.length).1 <;> rfl
  exact hgetD.of_eq fun w ↦ whileLoopState_eq φb φS w.length w

private lemma whileLoopFuel_realizes_whileIter {X : Type*} {δX : Representation X}
    {b : X → PlotkinFlat Kleene} {S : X → PlotkinFlat X}
    {φb φS : List ℕ → List ℕ}
    (hmb : IsPrefixMonotone φb) (hmS : IsPrefixMonotone φS)
    (hrb : IsMultiRealizer δX kleeneRep (fun x ↦ (b x).carrier) (evalWordMachine φb))
    (hrS : IsMultiRealizer δX δX (fun x ↦ (S x).carrier) (evalWordMachine φS))
    (n : ℕ) :
    IsMultiRealizer δX δX (fun x ↦ (PlotkinFlat.whileIter b S n x).carrier)
      (evalWordMachine (whileLoopFuel φb φS n)) := by
  induction n with
  | zero =>
    intro p x _ hnb
    exfalso; apply hnb; change Flat.bot ∈ (⊥ : PlotkinFlat X); rfl
  | succ n ih =>
    intro p x hxp hnb
    have hnb' : Flat.bot ∉ PlotkinFlat.whileOp b S (PlotkinFlat.whileIter b S n) x := hnb
    rw [PlotkinFlat.whileOp_def, PlotkinFlat.bot_mem_ext1_iff] at hnb'
    push Not at hnb'
    obtain ⟨hnbb, hnb_branch⟩ := hnb'
    obtain ⟨qb, hqb, c, hcb, hcq⟩ := hrb hxp hnbb
    have hnb_c := hnb_branch c hcb
    cases c with
    | tt =>
      simp only [PlotkinFlat.semcond_tt, PlotkinFlat.bot_mem_ext_iff] at hnb_c
      push Not at hnb_c
      obtain ⟨hnbS, hnb_iter⟩ := hnb_c
      obtain ⟨p', hp', x', hx'S, hx'p'⟩ := hrS hxp hnbS
      obtain ⟨q, hq, y, hy, hyq⟩ := ih hx'p' (hnb_iter x' hx'S)
      obtain ⟨M, hM⟩ := firstNonZeroInt_of_kleene_tt hmb hqb hcq
      have hcomp_mem : q ∈ evalWordMachine (whileLoopFuel φb φS n ∘ φS) p := by
        rw [hmS.evalWordMachine_comp (whileLoopFuel_isPrefixMonotone hmb hmS n),
          Part.mem_bind_iff]
        exact ⟨p', hp', hq⟩
      have hmono_n := whileLoopFuel_isPrefixMonotone hmb hmS n
      have hmono_succ := whileLoopFuel_isPrefixMonotone hmb hmS (n + 1)
      refine ⟨q, hmono_succ.mem_evalWordMachine_iff_exists_getElem?.mpr fun k ↦ ?_,
        y, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.tt, hcb,
          PlotkinFlat.val_mem_ext_iff.mpr ⟨x', hx'S, hy⟩⟩, hyq⟩
      obtain ⟨m, hm⟩ := (hmono_n.comp hmS).mem_evalWordMachine_iff_exists_getElem?.mp hcomp_mem k
      refine ⟨max M m, ?_⟩
      have hm' := (hmono_n.comp hmS).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_right M m)) hm
      simpa [whileLoopFuel, hM (max M m) (le_max_left M m)] using hm'
    | ff =>
      obtain ⟨M, hM⟩ := firstNonZeroInt_of_kleene_ff hmb hqb hcq
      have hmono_succ := whileLoopFuel_isPrefixMonotone hmb hmS (n + 1)
      refine ⟨p, hmono_succ.mem_evalWordMachine_iff_exists_getElem?.mpr fun k ↦ ?_,
        x, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.ff, hcb, PlotkinFlat.mem_pure_iff.mpr rfl⟩, hxp⟩
      refine ⟨max M (k + 1), ?_⟩
      simp [whileLoopFuel, hM (max M (k + 1)) (le_max_left M (k + 1))]
    | uu =>
      exfalso; apply hnb_c; change Flat.bot ∈ (⊥ : PlotkinFlat X); rfl

/-- **Proposition 4.5** (`p:loop`, uniform realizer form): `whileWordMachine φb φS` realizes
`PlotkinFlat.whileLfp b S` uniformly for any prefix-monotone word machines `φb, φS` realizing
`b` and `S`. -/
theorem whileWordMachine_realizes_whileLfp {X : Type*} {δX : Representation X}
    {b : X → PlotkinFlat Kleene} {S : X → PlotkinFlat X}
    {φb φS : List ℕ → List ℕ}
    (hmb : IsPrefixMonotone φb) (hmS : IsPrefixMonotone φS)
    (hrb : IsMultiRealizer δX kleeneRep (fun x ↦ (b x).carrier) (evalWordMachine φb))
    (hrS : IsMultiRealizer δX δX (fun x ↦ (S x).carrier) (evalWordMachine φS)) :
    IsMultiRealizer δX δX (fun x ↦ (PlotkinFlat.whileLfp b S x).carrier)
      (evalWordMachine (whileWordMachine φb φS)) := by
  intro p x hxp hnb
  have hnb' : Flat.bot ∉ PlotkinFlat.whileLfp b S x := hnb
  rw [PlotkinFlat.bot_mem_whileLfp_iff] at hnb'
  push Not at hnb'
  obtain ⟨n, hn⟩ := hnb'
  obtain ⟨q, hq, y, hy, hyq⟩ := whileLoopFuel_realizes_whileIter hmb hmS hrb hrS n hxp hn
  have hmono_n := whileLoopFuel_isPrefixMonotone hmb hmS n
  have hmono_w := whileWordMachine_isPrefixMonotone hmb hmS
  refine ⟨q, hmono_w.mem_evalWordMachine_iff_exists_getElem?.mpr fun k ↦ ?_,
    y, PlotkinFlat.val_mem_whileLfp_iff.mpr ⟨n, hy⟩, hyq⟩
  obtain ⟨m, hm⟩ := hmono_n.mem_evalWordMachine_iff_exists_getElem?.mp hq k
  refine ⟨max n m, ?_⟩
  have hm' := hmono_n.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right n m)) hm
  have hpre : whileLoopFuel φb φS n (prefixWord p (max n m)) <+:
      whileWordMachine φb φS (prefixWord p (max n m)) := by
    have hlen : n ≤ (prefixWord p (max n m)).length := by simp
    exact whileLoopFuel_mono_fuel hlen (prefixWord p (max n m))
  obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hm'
  rw [← hval]
  exact List.prefix_iff_getElem?.mp hpre k hklen

/-- **Proposition 4.5** (`p:loop`): `PlotkinFlat.whileLfp b S` is computable whenever `b` and `S`
are computable. -/
theorem isComputablePlotkin_whileLfp {X : Type*} {δX : Representation X}
    {b : X → PlotkinFlat Kleene} {S : X → PlotkinFlat X}
    (hb : IsComputablePlotkin δX kleeneRep b) (hS : IsComputablePlotkin δX δX S) :
    IsComputablePlotkin δX δX (PlotkinFlat.whileLfp b S) := by
  obtain ⟨_, hFb, hrb⟩ := hb
  obtain ⟨φb, hcb, hmb, rfl⟩ := isType2Computable_iff.mp hFb
  obtain ⟨_, hFS, hrS⟩ := hS
  obtain ⟨φS, hcS, hmS, rfl⟩ := isType2Computable_iff.mp hFS
  exact ⟨evalWordMachine (whileWordMachine φb φS),
    isType2Computable_iff.mpr
      ⟨whileWordMachine φb φS, whileWordMachine_computable hcb hcS,
        whileWordMachine_isPrefixMonotone hmb hmS, rfl⟩,
    whileWordMachine_realizes_whileLfp hmb hmS hrb hrS⟩

/-! ### 5. Limit Operator for Real Programs (`Definition 4.7` & `Theorem 4.8`) -/
/-- Exact real limit operator of a real program (`Definition 4.7`): returns `x` if every
nondeterministic output at every precision `p : ℤ` is non-`⊥` and within `2^p` of `x`, else `⊥`. -/
noncomputable def realLimitFlat {X : Type*} (g : ℤ × X → PlotkinFlat ℝ) (x : X) : Flat ℝ :=
  @dite (Flat ℝ)
    (∃ y : ℝ, ∀ p : ℤ, ∀ a ∈ g (p, x), ∃ r : ℝ, a = .val r ∧ |r - y| ≤ (2 : ℝ) ^ p)
    (Classical.propDecidable _)
    (fun h ↦ .val (Classical.choose h))
    (fun _ ↦ .bot)

theorem realLimitFlat_unique {X : Type*} {g : ℤ × X → PlotkinFlat ℝ} {x : X} {y₁ y₂ : ℝ}
    (h₁ : ∀ p : ℤ, ∀ a ∈ g (p, x), ∃ r : ℝ, a = .val r ∧ |r - y₁| ≤ (2 : ℝ) ^ p)
    (h₂ : ∀ p : ℤ, ∀ a ∈ g (p, x), ∃ r : ℝ, a = .val r ∧ |r - y₂| ≤ (2 : ℝ) ^ p) :
    y₁ = y₂ := by
  by_contra hne
  have hpos : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (half_pos hpos))).exists
  obtain ⟨a, ha⟩ := (g (-(n : ℤ), x)).nonempty
  obtain ⟨r₁, hr₁, hd₁⟩ := h₁ (-(n : ℤ)) a ha
  obtain ⟨r₂, hr₂, hd₂⟩ := h₂ (-(n : ℤ)) a ha
  have hr : r₁ = r₂ := Flat.val.inj (hr₁.symm.trans hr₂)
  subst hr
  have htri : |y₁ - y₂| ≤ |r₁ - y₁| + |r₁ - y₂| := by
    have : y₁ - y₂ = (r₁ - y₂) - (r₁ - y₁) := by ring
    rw [this]; exact (abs_sub _ _).trans_eq (add_comm _ _)
  linarith

theorem realLimitFlat_eq_val_iff {X : Type*} {g : ℤ × X → PlotkinFlat ℝ} {x : X} {y : ℝ} :
    realLimitFlat g x = .val y ↔
      ∀ p : ℤ, ∀ a ∈ g (p, x), ∃ r : ℝ, a = .val r ∧ |r - y| ≤ (2 : ℝ) ^ p := by
  unfold realLimitFlat
  by_cases h : ∃ y : ℝ, ∀ p : ℤ, ∀ a ∈ g (p, x), ∃ r : ℝ, a = .val r ∧ |r - y| ≤ (2 : ℝ) ^ p
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [Flat.val.injEq]
    constructor
    · rintro rfl; exact Classical.choose_spec h
    · intro hy; exact realLimitFlat_unique (Classical.choose_spec h) hy
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [reduceCtorEq, false_iff]
    exact fun hy ↦ h ⟨y, hy⟩

/-- Interleave a constant symbol `c` at even indices with a word `w` at odd indices (length
`2 * w.length`). -/
private def pairConstWord (c : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (2 * w.length)).map fun i ↦ if i.bodd then w.getD i.div2 0 else c

private lemma pairConstWord_prefixWord (c : ℕ) (p : ℕ → ℕ) (n : ℕ) :
    pairConstWord c (prefixWord p n) = prefixWord (pairStream (fun _ ↦ c) p) (2 * n) := by
  refine List.ext_getElem (by simp [pairConstWord]) fun i hi _ ↦ ?_
  simp only [pairConstWord, length_prefixWord, List.length_map, List.length_range] at hi
  simp only [pairConstWord, length_prefixWord, List.getElem_map, List.getElem_range,
    getElem_prefixWord, pairStream_apply]
  cases hb : i.bodd
  · simp
  · have hdiv : i.div2 < n := by
      have h1 := Nat.bodd_add_div2 i
      rw [hb, Bool.toNat_true] at h1; omega
    simp only [↓reduceIte, Bool.cond_true]
    exact getD_prefixWord p hdiv 0

private lemma pairConstWord_prefix {c : ℕ} {u v : List ℕ} (huv : u <+: v) :
    pairConstWord c u <+: pairConstWord c v := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [pairConstWord, huv.length_le]) fun i hi _ ↦ ?_
  simp only [pairConstWord, List.length_map, List.length_range] at hi
  simp only [pairConstWord, List.getElem_take, List.getElem_map, List.getElem_range]
  cases hb : i.bodd
  · simp
  · have hdiv : i.div2 < u.length := by
      have h1 := Nat.bodd_add_div2 i
      rw [hb, Bool.toNat_true] at h1; omega
    have hdivv : i.div2 < v.length := lt_of_lt_of_le hdiv huv.length_le
    simp only [↓reduceIte, List.getD_eq_getElem _ _ hdiv, List.getD_eq_getElem _ _ hdivv]
    exact huv.getElem hdiv

private lemma computable_pairConstWord : Computable₂ pairConstWord := by
  have hcell : Computable fun q : (ℕ × List ℕ) × ℕ ↦
      bif q.2.bodd then q.1.2.getD q.2.div2 0 else q.1.1 :=
    Computable.cond (Computable.nat_bodd.comp Computable.snd)
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.nat_div2.comp Computable.snd))
      (Computable.fst.comp Computable.fst)
  have hrec : Computable fun p : ℕ × List ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
        (fun i prev ↦ prev ++ [bif i.bodd then p.2.getD i.div2 0 else p.1])
        (2 * p.2.length) :=
    Computable.nat_rec
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.list_length.comp Computable.snd))
      (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (hcell.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  have hmain : Computable fun p : ℕ × List ℕ ↦ pairConstWord p.1 p.2 := by
    refine hrec.of_eq fun p ↦ ?_
    dsimp only [pairConstWord]
    have hcond : ∀ i : ℕ, (bif i.bodd then p.2.getD i.div2 0 else p.1) =
        if i.bodd then p.2.getD i.div2 0 else p.1 := fun i ↦ by cases i.bodd <;> rfl
    generalize 2 * p.2.length = L
    induction L with
    | zero => simp
    | succ L ih =>
      dsimp only
      rw [ih, List.range_succ, List.map_append, List.map_singleton, hcond]
  exact hmain.to₂

/-- Limit computability for **Theorem 4.8**: `realLimitFlat g` is `(δX, realRep)`-computable
whenever `g : ℤ × X → PlotkinFlat ℝ` is `(intRep.prod δX, realRep)`-computable. -/
theorem isComputablePartial_realLimitFlat {X : Type*} {δX : Representation X}
    {g : ℤ × X → PlotkinFlat ℝ} (hg : IsComputablePlotkin (intRep.prod δX) realRep g) :
    IsComputablePartial δX realRep (realLimitFlat g) := by
  obtain ⟨_, hFg, hrφ⟩ := hg
  obtain ⟨φ, hcφ, hmφ, rfl⟩ := isType2Computable_iff.mp hFg
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    let c := encodeInt (-((n + 2 : ℕ) : ℤ))
    ((φ (pairConstWord c w))[n + 2]?).map fun code ↦
      encodeInt ((decodeInt code + 2) / (4 : ℤ))
  have hstep_comp : Computable₂ step := by
    have hc : Computable fun p : List ℕ × ℕ ↦ encodeInt (-((p.2 + 2 : ℕ) : ℤ)) :=
      computable_encodeInt.comp
        (primrec_int_neg.to_comp.comp
          (primrec_int_ofNat.to_comp.comp
            (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))))
    have hget : Computable fun p : List ℕ × ℕ ↦
        (φ (pairConstWord (encodeInt (-((p.2 + 2 : ℕ) : ℤ))) p.1))[p.2 + 2]? :=
      Computable.list_getElem?.comp
        (hcφ.comp (computable_pairConstWord.comp hc Computable.fst))
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))
    have hmap : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        encodeInt ((decodeInt q.2 + 2) / (4 : ℤ)) :=
      computable_encodeInt.comp
        ((computable_int_ediv_const 4 (by omega)).comp
          (primrec_int_add.to_comp.comp (computable_decodeInt.comp Computable.snd)
            (Computable.const (2 : ℤ))))
    exact (Computable.option_map hget hmap.to₂).to₂
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.map_eq_some_iff.mp hb with ⟨code, hcode, rfl⟩
    rw [hmφ.getElem?_eq_some (pairConstWord_prefix huv) hcode]; rfl
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p x y hxp hlim ↦ ?_⟩
  have hspec := realLimitFlat_eq_val_iff.mp hlim
  have hcoord : ∀ n : ℕ,
      ∃ q ∈ evalWordMachine φ (pairStream (fun _ ↦ encodeInt (-((n + 2 : ℕ) : ℤ))) p),
        ∃ r : ℝ, Flat.val r ∈ g (-((n + 2 : ℕ) : ℤ), x) ∧ r ∈ realRep q := fun n ↦ by
    have hmemp : (-((n + 2 : ℕ) : ℤ), x) ∈
        (intRep.prod δX) (pairStream (fun _ ↦ encodeInt (-((n + 2 : ℕ) : ℤ))) p) := by
      simp [hxp]
    have hnb : Flat.bot ∉ (g (-((n + 2 : ℕ) : ℤ), x)).carrier := fun hbot ↦ by
      obtain ⟨r, hr, _⟩ := hspec (-((n + 2 : ℕ) : ℤ)) .bot hbot
      cases hr
    exact hrφ hmemp hnb
  choose qs hqs rs hrs hrq using hcoord
  let out : ℕ → ℕ := fun n ↦ encodeInt ((intStream (qs n) (n + 2) + 2) / (4 : ℤ))
  refine ⟨out, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_,
    mem_realRep_iff.mpr fun n ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hmφ.mem_evalWordMachine_iff_exists_getElem?.mp (hqs n) (n + 2)
    refine ⟨m, ?_⟩
    have hm2 := hmφ.getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (show m ≤ 2 * m by omega)) hm
    rw [← pairConstWord_prefixWord] at hm2
    simp only [step, out, hm2, Option.map_some, intStream_apply]
  · set a : ℤ := intStream (qs n) (n + 2)
    set qz : ℤ := (a + 2) / (4 : ℤ)
    have hout : intStream out n = qz := by simp [out, a, qz]
    rw [hout]
    obtain ⟨r', hr', hdist⟩ := hspec (-((n + 2 : ℕ) : ℤ)) (.val (rs n)) (hrs n)
    have hreq : rs n = r' := Flat.val.inj hr'
    subst hreq
    have hra : |rs n - (a : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))| ≤
        (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := mem_realRep_iff.mp (hrq n) (n + 2)
    have hdiv := Int.mul_ediv_add_emod (a + 2) (4 : ℤ)
    have hmod0 : 0 ≤ (a + 2) % 4 := Int.emod_nonneg _ (by omega)
    have hmod4 : (a + 2) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
    have hq_dist : |(a : ℝ) - 4 * (qz : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = 4 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      have : -((n + 2 : ℕ) : ℤ) = -(n : ℤ) + (-2 : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num)]; norm_num; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := zpow_pos (by positivity) _
    have hmul : (qz : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
        (4 * (qz : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by rw [hpow]; ring
    rw [hmul]
    have htri : |y - 4 * (qz : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))| ≤
        |y - rs n| + |rs n - (a : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))| +
          |((a : ℝ) - 4 * (qz : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))| := by
      have h1 : y - 4 * (qz : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) =
          (y - rs n) + ((rs n - (a : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) +
            ((a : ℝ) - 4 * (qz : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ))) := by ring
      rw [h1]
      have h2 := abs_add_le (rs n - (a : ℝ) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)))
        (((a : ℝ) - 4 * (qz : ℝ)) * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)))
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_sub_comm y (rs n), abs_mul, abs_of_pos hpow_pos] at htri
    nlinarith
end Papers.arxiv_1608_05787
