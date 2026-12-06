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

public import Papers.arxiv_1608_05787.PrimitiveOps

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computability of Plotkin Powerdomain Combinators, Loops, and Limits

Formalizes **Examples 2.2** (`exa:primitive2`), **Proposition 4.5** (`p:loop`, uniform
computability of `whileLfp`), and the limit computability step for **Theorem 4.8** of
`arXiv:1608.05787v10` (`lmcs_final.tex`):

- **Examples 2.2(1–3)**: computability of `PlotkinFlat.embed`, Kleisli composition
  `PlotkinFlat.ext`, binary pairing `extPair`, and finite tuple lifting `tupleFin`.
- **Examples 2.2(4)**: computability of nondeterministic `PlotkinFlat.semchoose`.
- **Examples 2.2(5)**: computability of conditional `semcond†₁ ∘ ⟨f, g, h⟩`.
- **Examples 2.2(6)**: computability of continuous real conditional `semkond†₁ ∘ ⟨f, g, h⟩`,
  using a prefix-consistent parallel race that handles divergence on untaken branches cleanly.
- **Proposition 4.5**: explicit uniform prefix-monotone word-machine combinator
  `whileWordMachine φ_b φ_S` realizing `PlotkinFlat.whileLfp b S`.
- **Limit operator** (`realLimitFlat` & `isComputablePartial_realLimitFlat`) for real programs.

## Main declarations

- `Papers.arxiv_1608_05787.isComputablePlotkin_embed`, `isComputablePlotkin_ext`,
  `isComputablePlotkin_extPair`, `isComputablePlotkin_tupleFin`,
  `isComputablePlotkin_semchoose`, `isComputablePlotkin_semcond`, `isComputablePlotkin_semkond`.
- `Papers.arxiv_1608_05787.whileLoopFuel`, `whileWordMachine`,
  `whileWordMachine_realizes_whileLfp`, `isComputablePlotkin_whileLfp` (**Proposition 4.5**).
- `Papers.arxiv_1608_05787.realLimitFlat`, `isComputablePartial_realLimitFlat`.
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 1. Examples 2.2(1–3): Embedding, Kleisli Composition, Pairing, Tupling -/
/-- **Examples 2.2(1)**: embedding a computable partial function into `PlotkinFlat` is
computable. -/
theorem isComputablePlotkin_embed {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X → Flat Y}
    (hf : IsComputablePartial δX δY f) :
    IsComputablePlotkin δX δY (PlotkinFlat.embed f) := by
  obtain ⟨F, hF, hreal⟩ := hf
  refine ⟨F, hF, fun p x hxp hnb ↦ ?_⟩
  cases hfx : f x with
  | bot =>
    exfalso; apply hnb
    change Flat.bot ∈ PlotkinFlat.embed f x
    simp [PlotkinFlat.embed_def, hfx]
  | val y =>
    obtain ⟨q, hqp, hyq⟩ := hreal hxp hfx
    refine ⟨q, hqp, y, ?_, hyq⟩
    change Flat.val y ∈ PlotkinFlat.embed f x
    simp [PlotkinFlat.embed_def, hfx]

/-- **Examples 2.2(2)**: Kleisli composition `g† ∘ f` of computable Plotkin functions is
computable. -/
theorem isComputablePlotkin_ext {X Y Z : Type*}
    {δX : Representation X} {δY : Representation Y} {δZ : Representation Z}
    {f : X → PlotkinFlat Y} {g : Y → PlotkinFlat Z}
    (hf : IsComputablePlotkin δX δY f) (hg : IsComputablePlotkin δY δZ g) :
    IsComputablePlotkin δX δZ (fun x ↦ PlotkinFlat.ext g (f x)) := by
  obtain ⟨F, hF, hrF⟩ := hf
  obtain ⟨G, hG, hrG⟩ := hg
  refine ⟨fun p ↦ (F p).bind G, hG.comp hF, fun p x hxp hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.ext g (f x) := hnb
  rw [PlotkinFlat.bot_mem_ext_iff] at hnb'
  push Not at hnb'
  obtain ⟨hnbf, hnbg⟩ := hnb'
  obtain ⟨q, hqp, y, hyf, hyq⟩ := hrF hxp hnbf
  obtain ⟨r, hrq, z, hzg, hzr⟩ := hrG hyq (hnbg y hyf)
  refine ⟨r, Part.mem_bind_iff.mpr ⟨q, hqp, hrq⟩, z, ?_, hzr⟩
  exact PlotkinFlat.val_mem_ext_iff.mpr ⟨y, hyf, hzg⟩

/-- Pairing two computable Plotkin functions into `PlotkinFlat (Y × Z)`. -/
theorem isComputablePlotkin_pair {X Y Z : Type*}
    {δX : Representation X} {δY : Representation Y} {δZ : Representation Z}
    {f : X → PlotkinFlat Y} {g : X → PlotkinFlat Z}
    (hf : IsComputablePlotkin δX δY f) (hg : IsComputablePlotkin δX δZ g) :
    IsComputablePlotkin δX (δY.prod δZ)
      (fun x ↦ PlotkinFlat.extPair (fun y z ↦ PlotkinFlat.pure (y, z)) (f x) (g x)) := by
  obtain ⟨F, hF, hrF⟩ := hf
  obtain ⟨G, hG, hrG⟩ := hg
  refine ⟨fun p ↦ (F p).bind fun q₁ ↦ (G p).map fun q₂ ↦ pairStream q₁ q₂, hF.pair hG,
    fun p x hxp hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.extPair (fun y z ↦ PlotkinFlat.pure (y, z)) (f x) (g x) := hnb
  rw [PlotkinFlat.bot_mem_extPair_iff] at hnb'
  push Not at hnb'
  obtain ⟨hnbf, hnbg, _⟩ := hnb'
  obtain ⟨q₁, hq₁, y, hyf, hyq₁⟩ := hrF hxp hnbf
  obtain ⟨q₂, hq₂, z, hzg, hzq₂⟩ := hrG hxp hnbg
  refine ⟨pairStream q₁ q₂, Part.mem_bind_iff.mpr ⟨q₁, hq₁, Part.mem_map _ hq₂⟩, (y, z), ?_, ?_⟩
  · exact PlotkinFlat.val_mem_extPair_iff.mpr ⟨y, z, hyf, hzg, PlotkinFlat.mem_pure_iff.mpr rfl⟩
  · simp [hyq₁, hzq₂]

/-- **Examples 2.2(3a)**: binary multivariate composition `h† ∘ ⟨f, g⟩` is computable. -/
theorem isComputablePlotkin_extPair {X Y Z W : Type*}
    {δX : Representation X} {δY : Representation Y} {δZ : Representation Z}
    {δW : Representation W}
    {f : X → PlotkinFlat Y} {g : X → PlotkinFlat Z} {h : Y × Z → PlotkinFlat W}
    (hf : IsComputablePlotkin δX δY f) (hg : IsComputablePlotkin δX δZ g)
    (hh : IsComputablePlotkin (δY.prod δZ) δW h) :
    IsComputablePlotkin δX δW (fun x ↦ PlotkinFlat.extPair (fun y z ↦ h (y, z)) (f x) (g x)) := by
  have hcomp := isComputablePlotkin_ext (isComputablePlotkin_pair hf hg) hh
  have heq : (fun x ↦ PlotkinFlat.ext h
      (PlotkinFlat.extPair (fun y z ↦ PlotkinFlat.pure (y, z)) (f x) (g x))) =
      fun x ↦ PlotkinFlat.extPair (fun y z ↦ h (y, z)) (f x) (g x) := by
    funext x; apply PlotkinFlat.ext_set; intro c
    cases c with
    | bot =>
      rw [PlotkinFlat.bot_mem_ext_iff, PlotkinFlat.bot_mem_extPair_iff,
        PlotkinFlat.bot_mem_extPair_iff]
      simp only [PlotkinFlat.mem_pure_iff, reduceCtorEq,
        PlotkinFlat.val_mem_extPair_iff, Flat.val.injEq]
      constructor
      · rintro ((h1 | h2 | ⟨_, _, _, _, h3⟩) | ⟨⟨y, z⟩, ⟨y', z', hy', hz', heq⟩, hb⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact False.elim h3
        · cases heq; exact Or.inr (Or.inr ⟨y, z, hy', hz', hb⟩)
      · rintro (h1 | h2 | ⟨y, z, hy, hz, hb⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inr ⟨(y, z), ⟨y, z, hy, hz, rfl⟩, hb⟩
    | val w =>
      rw [PlotkinFlat.val_mem_ext_iff, PlotkinFlat.val_mem_extPair_iff]
      simp only [PlotkinFlat.val_mem_extPair_iff, PlotkinFlat.mem_pure_iff, Flat.val.injEq]
      constructor
      · rintro ⟨⟨y, z⟩, ⟨y', z', hy', hz', heq⟩, hw⟩
        cases heq; exact ⟨y, z, hy', hz', hw⟩
      · rintro ⟨y, z, hy, hz, hw⟩
        exact ⟨(y, z), ⟨y, z, hy, hz, rfl⟩, hw⟩
  rwa [heq] at hcomp

/-- Finite family of computable word machines combined into one `finRep` word machine. -/
theorem isComputablePlotkin_tupleFin {n : ℕ} {X : Type*} {Y : Fin n → Type*}
    {δX : Representation X} {δY : ∀ i : Fin n, Representation (Y i)}
    {f : ∀ i : Fin n, X → PlotkinFlat (Y i)}
    (hf : ∀ i : Fin n, IsComputablePlotkin δX (δY i) (f i)) :
    IsComputablePlotkin δX (finRep δY) (fun x ↦ PlotkinFlat.tupleFin (fun i ↦ f i x)) := by
  have hex : ∀ i : Fin n, ∃ φ : List ℕ → List ℕ,
      Computable φ ∧ IsPrefixMonotone φ ∧ IsMultiRealizer δX (δY i) (fun x ↦ (f i x).carrier)
        (evalWordMachine φ) := fun i ↦ by
    obtain ⟨F, hF, hreal⟩ := hf i
    obtain ⟨φ, hcomp, hmono, rfl⟩ := isType2Computable_iff.mp hF
    exact ⟨φ, hcomp, hmono, hreal⟩
  choose φ hcφ hmonoφ hrealφ using hex
  let step : List ℕ → ℕ → Option ℕ := fun w idx ↦
    if h : idx.unpair.1 < n then (φ ⟨idx.unpair.1, h⟩ w)[idx.unpair.2]? else some 0
  have hstep_comp : Computable₂ step := by
    have hdispatch : ∀ (m : ℕ) (g : Fin m → List ℕ → List ℕ),
        (∀ i : Fin m, Computable (g i)) →
        Computable fun p : List ℕ × ℕ ↦
          if h : p.2.unpair.1 < m then (g ⟨p.2.unpair.1, h⟩ p.1)[p.2.unpair.2]? else some 0 := by
      intro m
      induction m with
      | zero =>
        intro _ _
        refine (Computable.const (some 0)).of_eq fun p ↦ ?_
        simp
      | succ m ih =>
        intro g hg
        have hprev := ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc)
        have hlast : Computable fun p : List ℕ × ℕ ↦
            (g ⟨m, Nat.lt_succ_self m⟩ p.1)[p.2.unpair.2]? :=
          Computable.list_getElem?.comp ((hg ⟨m, Nat.lt_succ_self m⟩).comp Computable.fst)
            (Computable.snd.comp (Computable.unpair.comp Computable.snd))
        have heq_m : ComputablePred fun p : List ℕ × ℕ ↦ p.2.unpair.1 = m :=
          Computable.computablePred
            (Primrec.eq.decide.to_comp.comp
              (Computable.fst.comp (Computable.unpair.comp Computable.snd))
              (Computable.const m))
        refine (computable_ite heq_m hlast hprev).of_eq fun p ↦ ?_
        by_cases hm : p.2.unpair.1 = m
        · simp [hm]
        · by_cases hlt : p.2.unpair.1 < m
          · have hlt' : p.2.unpair.1 < m + 1 := Nat.lt_succ_of_lt hlt
            simp [hm, hlt, hlt']
          · have hlt' : ¬ p.2.unpair.1 < m + 1 := by omega
            simp [hm, hlt, hlt']
    exact (hdispatch n φ hcφ).to₂
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [step] at hb ⊢
    split_ifs at hb ⊢ with h
    · exact (hmonoφ ⟨idx.unpair.1, h⟩).getElem?_eq_some huv hb
    · exact hb
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p x hxp hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.tupleFin (fun i ↦ f i x) := hnb
  rw [PlotkinFlat.bot_mem_tupleFin_iff] at hnb'
  push Not at hnb'
  have hcoord : ∀ i : Fin n, ∃ q ∈ evalWordMachine (φ i) p,
      ∃ y : Y i, Flat.val y ∈ f i x ∧ y ∈ δY i q :=
    fun i ↦ hrealφ i hxp (hnb' i)
  choose qs hqs ys hys hyq using hcoord
  let out : ℕ → ℕ := tupleStream fun k ↦ if h : k < n then qs ⟨k, h⟩ else fun _ ↦ 0
  refine ⟨out, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ?_,
    ys, PlotkinFlat.val_mem_tupleFin_iff.mpr hys, mem_finRep_iff.mpr ⟨fun i ↦ ?_, fun k hk m ↦ ?_⟩⟩
  · dsimp only [step, out]
    rw [tupleStream_apply]
    split_ifs with h
    · exact (hmonoφ ⟨idx.unpair.1, h⟩).mem_evalWordMachine_iff_exists_getElem?.mp
        (hqs ⟨idx.unpair.1, h⟩) idx.unpair.2
    · exact ⟨0, rfl⟩
  · have hqeq : untupleStream out i.val = qs i := by
      ext m; simp [out, i.isLt]
    rw [hqeq]; exact hyq i
  · simp [out, not_lt.mpr hk]

/-- **Examples 2.2(3b)**: `n`-ary multivariate composition `g† ∘ ⟨f_0, …, f_{n-1}⟩` is
computable. -/
theorem isComputablePlotkin_extFin {n : ℕ} {X Z : Type*} {Y : Fin n → Type*}
    {δX : Representation X} {δY : ∀ i : Fin n, Representation (Y i)} {δZ : Representation Z}
    {f : ∀ i : Fin n, X → PlotkinFlat (Y i)} {g : (∀ i : Fin n, Y i) → PlotkinFlat Z}
    (hf : ∀ i : Fin n, IsComputablePlotkin δX (δY i) (f i))
    (hg : IsComputablePlotkin (finRep δY) δZ g) :
    IsComputablePlotkin δX δZ (fun x ↦ PlotkinFlat.ext g (PlotkinFlat.tupleFin (fun i ↦ f i x))) :=
  isComputablePlotkin_ext (isComputablePlotkin_tupleFin hf) hg

/-! ### 2. Examples 2.2(4): Nondeterministic `semchoose` -/
/-- **Examples 2.2(4)**: `PlotkinFlat.semchoose n` is computable for every `n : ℕ`. -/
theorem isComputablePlotkin_semchoose (n : ℕ) :
    IsComputablePlotkin (finRep (fun _ : Fin n ↦ kleeneRep)) intRep
      (PlotkinFlat.semchoose n) := by
  let check : List ℕ → ℕ → Option Bool := fun w t ↦
    if t.unpair.2 < n then
      (w[Nat.pair t.unpair.2 t.unpair.1]?).map fun c ↦ decide (decodeInt c = 1)
    else some false
  have hcheck_comp : Computable₂ check := by
    have hlt : ComputablePred fun p : List ℕ × ℕ ↦ p.2.unpair.2 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)) (Computable.const n))
    have hget : Computable fun p : List ℕ × ℕ ↦ p.1[Nat.pair p.2.unpair.2 p.2.unpair.1]? :=
      Computable.list_getElem?.comp Computable.fst
        (Primrec₂.natPair.to_comp.comp
          (Computable.snd.comp (Computable.unpair.comp Computable.snd))
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    have htest : Computable fun q : (List ℕ × ℕ) × ℕ ↦ decide (decodeInt q.2 = 1) :=
      Primrec.eq.decide.to_comp.comp (computable_decodeInt.comp Computable.snd)
        (Computable.const (1 : ℤ))
    exact (computable_ite hlt (Computable.option_map hget htest.to₂)
      (Computable.const (some false))).to₂
  have hcheck_cons : IsPrefixConsistent check := isPrefixConsistent_iff.mpr fun u v huv t b hb ↦ by
    dsimp only [check] at hb ⊢
    split_ifs at hb ⊢ with h
    · rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
      have hvc : v[Nat.pair t.unpair.2 t.unpair.1]? = some c :=
        isPrefixConsistent_iff.mp
          (isPrefixConsistent_getElem?_comp (fun s ↦ Nat.pair s.unpair.2 s.unpair.1)) huv hc
      simp [hvc]
    · exact hb
  let step : List ℕ → ℕ → Option ℕ := fun w _ ↦
    (firstTrue check w).map fun t ↦ encodeInt (t.unpair.2 : ℤ)
  have hstep_comp : Computable₂ step :=
    (Computable.option_map ((computable_firstTrue hcheck_comp).comp Computable.fst)
      (computable_encodeInt.comp
        (primrec_int_ofNat.to_comp.comp
          (Computable.snd.comp (Computable.unpair.comp Computable.snd)))).to₂).to₂
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.map_eq_some_iff.mp hb with ⟨t, ht, rfl⟩
    rw [isPrefixConsistent_firstTrue hcheck_cons huv ht]; rfl
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p bs hbp hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.semchoose n bs := hnb
  rw [PlotkinFlat.bot_mem_semchoose_iff] at hnb'
  push Not at hnb'
  obtain ⟨i₀, hi₀⟩ := hnb'
  have hbs := (mem_finRep_iff.mp hbp).1
  have hki₀ := mem_kleeneRep_iff.mp (hbs i₀)
  rw [hi₀] at hki₀
  obtain ⟨N₀, _, hN₀⟩ := hki₀
  have hfound : ∃ t : ℕ, t.unpair.2 < n ∧
      decodeInt (p (Nat.pair t.unpair.2 t.unpair.1)) = 1 := by
    refine ⟨Nat.pair N₀ i₀.val, by simp [i₀.isLt], ?_⟩
    simpa [intStream_apply, untupleStream_apply] using hN₀ N₀ le_rfl
  let t₀ := Nat.find hfound
  have ht₀ := Nat.find_spec hfound
  have ht₀_min : ∀ j < t₀, ¬ (j.unpair.2 < n ∧
      decodeInt (p (Nat.pair j.unpair.2 j.unpair.1)) = 1) :=
    fun j hj ↦ Nat.find_min hfound hj
  let idx0 : Fin n := ⟨t₀.unpair.2, ht₀.1⟩
  have hbi₀ : bs idx0 = .tt := by
    have hki := mem_kleeneRep_iff.mp (hbs idx0)
    cases hval : bs idx0 with
    | tt => rfl
    | ff =>
      rw [hval] at hki
      obtain ⟨N, h0, h1⟩ := hki
      have heq : intStream (untupleStream p idx0.val) t₀.unpair.1 = 1 := by
        simpa [intStream_apply, untupleStream_apply, idx0] using ht₀.2
      rcases lt_or_ge t₀.unpair.1 N with hlt | hge
      · have := h0 _ hlt; omega
      · have := h1 _ hge; omega
    | uu =>
      rw [hval] at hki
      have := hki t₀.unpair.1
      have heq : intStream (untupleStream p idx0.val) t₀.unpair.1 = 1 := by
        simpa [intStream_apply, untupleStream_apply, idx0] using ht₀.2
      omega
  let M : ℕ := max (t₀ + 1)
    ((Finset.range (t₀ + 1)).sup (fun j ↦ Nat.pair j.unpair.2 j.unpair.1 + 1))
  have hftM : firstTrue check (prefixWord p M) = some t₀ := by
    rw [firstTrue_eq_some_iff]
    refine ⟨by simp [M], ?_, fun j hj ↦ ?_⟩
    · have hle : Nat.pair t₀.unpair.2 t₀.unpair.1 < M := by
        have hmem : t₀ ∈ Finset.range (t₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
        have hsup : Nat.pair t₀.unpair.2 t₀.unpair.1 + 1 ≤
            (Finset.range (t₀ + 1)).sup (fun j ↦ Nat.pair j.unpair.2 j.unpair.1 + 1) :=
          Finset.le_sup (f := fun j ↦ Nat.pair j.unpair.2 j.unpair.1 + 1) hmem
        omega
      have hlt : Nat.pair t₀.unpair.2 t₀.unpair.1 < (prefixWord p M).length := by simpa using hle
      have ht1 : t₀.unpair.2 < n := ht₀.1
      have ht2 : decodeInt (p (Nat.pair t₀.unpair.2 t₀.unpair.1)) = 1 := ht₀.2
      simp [check, ht1, List.getElem?_eq_getElem hlt, ht2]
    · dsimp only [check]
      split_ifs with hlt_n
      · have hle : Nat.pair j.unpair.2 j.unpair.1 < M := by
          have hmem : j ∈ Finset.range (t₀ + 1) := Finset.mem_range.mpr (by omega)
          have hsup : Nat.pair j.unpair.2 j.unpair.1 + 1 ≤
              (Finset.range (t₀ + 1)).sup (fun s ↦ Nat.pair s.unpair.2 s.unpair.1 + 1) :=
            Finset.le_sup (f := fun s ↦ Nat.pair s.unpair.2 s.unpair.1 + 1) hmem
          omega
        have hlt : Nat.pair j.unpair.2 j.unpair.1 < (prefixWord p M).length := by simpa using hle
        have hne : decodeInt (p (Nat.pair j.unpair.2 j.unpair.1)) ≠ 1 :=
          fun h1 ↦ ht₀_min j hj ⟨hlt_n, h1⟩
        simp [List.getElem?_eq_getElem hlt, decide_eq_false hne]
      · rfl
  refine ⟨fun _ ↦ encodeInt (t₀.unpair.2 : ℤ),
    hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun _ ↦
      ⟨M, by simp [step, hftM]⟩,
    (t₀.unpair.2 : ℤ),
    PlotkinFlat.val_mem_semchoose_iff.mpr ⟨idx0, hbi₀, rfl⟩,
    mem_intRep_iff.mpr fun _ ↦ by simp⟩

/-! ### 3. Examples 2.2(5–6): `semcond` and Continuous Real `semkond` -/
/-- Check whether entry `t` of a word of encoded integers is nonzero. -/
def firstNonZeroCheck (w : List ℕ) (t : ℕ) : Option Bool :=
  (w[t]?).map fun c ↦ decide (decodeInt c ≠ 0)

theorem computable_firstNonZeroCheck : Computable₂ firstNonZeroCheck := by
  have hmain : Computable fun p : List ℕ × ℕ ↦ firstNonZeroCheck p.1 p.2 :=
    (Computable.option_map (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp
          (computable_decodeInt.comp Computable.snd) (Computable.const (0 : ℤ)))).to₂).of_eq
      fun p ↦ by
        dsimp only [firstNonZeroCheck]
        cases p.1[p.2]? with
        | none => rfl
        | some c => by_cases h : decodeInt c = 0 <;> simp [h]
  exact hmain.to₂

theorem isPrefixConsistent_firstNonZeroCheck : IsPrefixConsistent firstNonZeroCheck :=
  isPrefixConsistent_iff.mpr fun u v huv t b hb ↦ by
    rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
    have hvc : v[t]? = some c :=
      isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp id) huv hc
    simp [firstNonZeroCheck, hvc]

/-- First nonzero decoded integer in a word `w : List ℕ`, if any. -/
def firstNonZeroInt (w : List ℕ) : Option ℤ :=
  (firstTrue firstNonZeroCheck w).bind fun t ↦ (w[t]?).map decodeInt

theorem computable_firstNonZeroInt : Computable firstNonZeroInt :=
  Computable.option_bind (computable_firstTrue computable_firstNonZeroCheck)
    (Computable.option_map (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (computable_decodeInt.comp Computable.snd).to₂).to₂

theorem firstNonZeroInt_prefix {u v : List ℕ} (huv : u <+: v) {z : ℤ}
    (h : firstNonZeroInt u = some z) : firstNonZeroInt v = some z := by
  dsimp only [firstNonZeroInt] at h ⊢
  rcases Option.bind_eq_some_iff.mp h with ⟨t, ht, hrest⟩
  rcases Option.map_eq_some_iff.mp hrest with ⟨c, hc, rfl⟩
  have hvc : v[t]? = some c :=
    isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp id) huv hc
  rw [isPrefixConsistent_firstTrue isPrefixConsistent_firstNonZeroCheck huv ht, Option.bind_some,
    hvc]; rfl

theorem firstNonZeroInt_of_kleene_tt {φ : List ℕ → List ℕ} (hmono : IsPrefixMonotone φ)
    {p q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ p) (htt : Kleene.tt ∈ kleeneRep q) :
    ∃ M, ∀ m ≥ M, firstNonZeroInt (φ (prefixWord p m)) = some 1 := by
  obtain ⟨N, h0, h1⟩ := mem_kleeneRep_iff.mp htt
  obtain ⟨M, hM⟩ := (hmono.mem_evalWordMachine_iff.mp hq).1 N
  have hcyl := (hmono.mem_evalWordMachine_iff.mp hq).2
  refine ⟨M, fun m hm ↦ ?_⟩
  have hlen : N < (φ (prefixWord p m)).length :=
    lt_of_lt_of_le hM (hmono.monotone_length_prefixWord p hm)
  have hft : firstTrue firstNonZeroCheck (φ (prefixWord p m)) = some N := by
    rw [firstTrue_eq_some_iff]
    refine ⟨hlen, ?_, fun j hj ↦ ?_⟩
    · have hqN := PiNat.mem_wordCylinder_iff.mp (hcyl m) N hlen
      have h1N : decodeInt (q N) = 1 := h1 N le_rfl
      simp [firstNonZeroCheck, List.getElem?_eq_getElem hlen, ← hqN, h1N]
    · have hjlen : j < (φ (prefixWord p m)).length := lt_trans hj hlen
      have hqj := PiNat.mem_wordCylinder_iff.mp (hcyl m) j hjlen
      have h0j : decodeInt (q j) = 0 := h0 j hj
      simp [firstNonZeroCheck, List.getElem?_eq_getElem hjlen, ← hqj, h0j]
  have hqN := PiNat.mem_wordCylinder_iff.mp (hcyl m) N hlen
  have h1N : decodeInt (q N) = 1 := h1 N le_rfl
  simp [firstNonZeroInt, hft, List.getElem?_eq_getElem hlen, ← hqN, h1N]

theorem firstNonZeroInt_of_kleene_ff {φ : List ℕ → List ℕ} (hmono : IsPrefixMonotone φ)
    {p q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ p) (hff : Kleene.ff ∈ kleeneRep q) :
    ∃ M, ∀ m ≥ M, firstNonZeroInt (φ (prefixWord p m)) = some (-1) := by
  obtain ⟨N, h0, h1⟩ := mem_kleeneRep_iff.mp hff
  obtain ⟨M, hM⟩ := (hmono.mem_evalWordMachine_iff.mp hq).1 N
  have hcyl := (hmono.mem_evalWordMachine_iff.mp hq).2
  refine ⟨M, fun m hm ↦ ?_⟩
  have hlen : N < (φ (prefixWord p m)).length :=
    lt_of_lt_of_le hM (hmono.monotone_length_prefixWord p hm)
  have hft : firstTrue firstNonZeroCheck (φ (prefixWord p m)) = some N := by
    rw [firstTrue_eq_some_iff]
    refine ⟨hlen, ?_, fun j hj ↦ ?_⟩
    · have hqN := PiNat.mem_wordCylinder_iff.mp (hcyl m) N hlen
      have h1N : decodeInt (q N) = -1 := h1 N le_rfl
      simp [firstNonZeroCheck, List.getElem?_eq_getElem hlen, ← hqN, h1N]
    · have hjlen : j < (φ (prefixWord p m)).length := lt_trans hj hlen
      have hqj := PiNat.mem_wordCylinder_iff.mp (hcyl m) j hjlen
      have h0j : decodeInt (q j) = 0 := h0 j hj
      simp [firstNonZeroCheck, List.getElem?_eq_getElem hjlen, ← hqj, h0j]
  have hqN := PiNat.mem_wordCylinder_iff.mp (hcyl m) N hlen
  have h1N : decodeInt (q N) = -1 := h1 N le_rfl
  simp [firstNonZeroInt, hft, List.getElem?_eq_getElem hlen, ← hqN, h1N]

private lemma firstNonZeroInt_of_kleene_uu {φ : List ℕ → List ℕ} (hmono : IsPrefixMonotone φ)
    {p q : ℕ → ℕ} (hq : q ∈ evalWordMachine φ p) (huu : Kleene.uu ∈ kleeneRep q) (m : ℕ) :
    firstNonZeroInt (φ (prefixWord p m)) = none := by
  have hcyl := (hmono.mem_evalWordMachine_iff.mp hq).2 m
  have h0 := mem_kleeneRep_iff.mp huu
  by_contra hne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hne
  rcases Option.bind_eq_some_iff.mp hz with ⟨t, ht, _⟩
  rw [firstTrue_eq_some_iff] at ht
  obtain ⟨hlen, hchk, _⟩ := ht
  have hqt := PiNat.mem_wordCylinder_iff.mp hcyl t hlen
  have h0t : decodeInt (q t) = 0 := h0 t
  simp [firstNonZeroCheck, List.getElem?_eq_getElem hlen, ← hqt, h0t] at hchk

/-- **Examples 2.2(5)**: conditional `semcond†₁ ∘ ⟨f, g, h⟩` is computable. -/
theorem isComputablePlotkin_semcond {X Y : Type*}
    {δX : Representation X} {δY : Representation Y}
    {f : X → PlotkinFlat Kleene} {g h : X → PlotkinFlat Y}
    (hf : IsComputablePlotkin δX kleeneRep f)
    (hg : IsComputablePlotkin δX δY g) (hh : IsComputablePlotkin δX δY h) :
    IsComputablePlotkin δX δY
      (fun x ↦ PlotkinFlat.ext1 PlotkinFlat.semcond (f x) (g x) (h x)) := by
  obtain ⟨_, hFf, hrf⟩ := hf
  obtain ⟨φf, hcf, hmf, rfl⟩ := isType2Computable_iff.mp hFf
  obtain ⟨_, hFg, hrg⟩ := hg
  obtain ⟨φg, hcg, hmg, rfl⟩ := isType2Computable_iff.mp hFg
  obtain ⟨_, hFh, hrh⟩ := hh
  obtain ⟨φh, hch, hmh, rfl⟩ := isType2Computable_iff.mp hFh
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    (firstNonZeroInt (φf w)).bind fun v ↦
      if v = 1 then (φg w)[k]? else if v = -1 then (φh w)[k]? else none
  have hstep_comp : Computable₂ step := by
    have hfnz : Computable fun p : List ℕ × ℕ ↦ firstNonZeroInt (φf p.1) :=
      computable_firstNonZeroInt.comp (hcf.comp Computable.fst)
    have h1 : ComputablePred fun q : (List ℕ × ℕ) × ℤ ↦ q.2 = 1 :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (1 : ℤ)))
    have hm1 : ComputablePred fun q : (List ℕ × ℕ) × ℤ ↦ q.2 = -1 :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (-1 : ℤ)))
    have hgetg : Computable fun q : (List ℕ × ℕ) × ℤ ↦ (φg q.1.1)[q.1.2]? :=
      Computable.list_getElem?.comp (hcg.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    have hgeth : Computable fun q : (List ℕ × ℕ) × ℤ ↦ (φh q.1.1)[q.1.2]? :=
      Computable.list_getElem?.comp (hch.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    exact (Computable.option_bind hfnz
      (computable_ite h1 hgetg (computable_ite hm1 hgeth (Computable.const none))).to₂).to₂
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.bind_eq_some_iff.mp hb with ⟨z, hz, hrest⟩
    rw [firstNonZeroInt_prefix (isPrefixMonotone_iff.mp hmf huv) hz, Option.bind_some]
    split_ifs at hrest ⊢
    · exact hmg.getElem?_eq_some huv hrest
    · exact hmh.getElem?_eq_some huv hrest
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p x hxp hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.ext1 PlotkinFlat.semcond (f x) (g x) (h x) := hnb
  rw [PlotkinFlat.bot_mem_ext1_iff] at hnb'
  push Not at hnb'
  obtain ⟨hnbf, hnb_branch⟩ := hnb'
  obtain ⟨qf, hqf, b, hbf, hbq⟩ := hrf hxp hnbf
  have hnb_b : Flat.bot ∉ PlotkinFlat.semcond b (g x) (h x) := hnb_branch b hbf
  cases b with
  | tt =>
    simp only [PlotkinFlat.semcond_tt] at hnb_b
    obtain ⟨qg, hqg, y, hyg, hyq⟩ := hrg hxp hnb_b
    obtain ⟨M, hM⟩ := firstNonZeroInt_of_kleene_tt hmf hqf hbq
    refine ⟨qg, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ?_,
      y, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.tt, hbf, hyg⟩, hyq⟩
    obtain ⟨m, hm⟩ := hmg.mem_evalWordMachine_iff_exists_getElem?.mp hqg k
    refine ⟨max M m, ?_⟩
    have hm' := hmg.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right M m)) hm
    simp [step, hM (max M m) (le_max_left M m), hm']
  | ff =>
    simp only [PlotkinFlat.semcond_ff] at hnb_b
    obtain ⟨qh, hqh, y, hyh, hyq⟩ := hrh hxp hnb_b
    obtain ⟨M, hM⟩ := firstNonZeroInt_of_kleene_ff hmf hqf hbq
    refine ⟨qh, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ?_,
      y, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.ff, hbf, hyh⟩, hyq⟩
    obtain ⟨m, hm⟩ := hmh.mem_evalWordMachine_iff_exists_getElem?.mp hqh k
    refine ⟨max M m, ?_⟩
    have hm' := hmh.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right M m)) hm
    simp [step, hM (max M m) (le_max_left M m), hm']
  | uu =>
    exfalso; apply hnb_b
    change Flat.bot ∈ (⊥ : PlotkinFlat Y); rfl

/-- Computable Euclidean division `z / c` by a positive constant `c : ℕ` on `ℤ`. -/
theorem computable_int_ediv_const (c : ℕ) (hc : 0 < c) :
    Computable fun z : ℤ ↦ z / (c : ℤ) := by
  have hl : Computable fun p : ℤ × ℕ ↦ (c : ℤ) * decodeInt p.2 :=
    primrec_int_mul.to_comp.comp (Computable.const (c : ℤ))
      (computable_decodeInt.comp Computable.snd)
  have hr : Computable fun p : ℤ × ℕ ↦ (c : ℤ) * (decodeInt p.2 + 1) :=
    primrec_int_mul.to_comp.comp (Computable.const (c : ℤ))
      (primrec_int_add.to_comp.comp (computable_decodeInt.comp Computable.snd)
        (Computable.const (1 : ℤ)))
  have hpred : ComputablePred fun p : ℤ × ℕ ↦
      (c : ℤ) * decodeInt p.2 ≤ p.1 ∧ p.1 < (c : ℤ) * (decodeInt p.2 + 1) :=
    computablePred_and (computablePred_int_le hl Computable.fst)
      (computablePred_int_lt Computable.fst hr)
  have hex : ∀ z : ℤ, ∃ k : ℕ,
      (c : ℤ) * decodeInt k ≤ z ∧ z < (c : ℤ) * (decodeInt k + 1) := by
    intro z
    refine ⟨encodeInt (z / (c : ℤ)), ?_, ?_⟩
    · rw [decodeInt_encodeInt]
      have hdiv := Int.mul_ediv_add_emod z (c : ℤ)
      have hmod0 : 0 ≤ z % (c : ℤ) := Int.emod_nonneg z (by omega)
      omega
    · rw [decodeInt_encodeInt]
      have hdiv := Int.mul_ediv_add_emod z (c : ℤ)
      have hmodc : z % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos z (by omega)
      linarith
  refine (computable_decodeInt.comp (Computable.find hpred hex)).of_eq fun z ↦ ?_
  obtain ⟨h1, h2⟩ := Nat.find_spec (hex z)
  have hdiv := Int.mul_ediv_add_emod z (c : ℤ)
  have hmod0 : 0 ≤ z % (c : ℤ) := Int.emod_nonneg z (by omega)
  have hmodc : z % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos z (by omega)
  have hcZ : (0 : ℤ) < (c : ℤ) := by omega
  have ha : decodeInt (Nat.find (hex z)) < z / (c : ℤ) + 1 :=
    lt_of_mul_lt_mul_left (by linarith) hcZ.le
  have hb : z / (c : ℤ) < decodeInt (Nat.find (hex z)) + 1 :=
    lt_of_mul_lt_mul_left (by linarith) hcZ.le
  omega

/-- Computability of `List.take` on `List ℕ`. -/
private lemma computable_list_take : Computable₂ (fun (n : ℕ) (w : List ℕ) ↦ w.take n) := by
  have hrec : Computable fun p : ℕ × List ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) ([] : List ℕ)
        (fun k prev ↦ match p.2[k]? with | none => prev | some a => prev ++ [a]) p.1 := by
    have hget : Computable fun q : (ℕ × List ℕ) × (ℕ × List ℕ) ↦ q.1.2[q.2.1]? :=
      Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    have hstep : Computable fun q : (ℕ × List ℕ) × (ℕ × List ℕ) ↦
        match q.1.2[q.2.1]? with | none => q.2.2 | some a => q.2.2 ++ [a] := by
      refine (Computable.option_casesOn hget (Computable.snd.comp Computable.snd)
        (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
          Computable.snd).to₂).of_eq fun q ↦ ?_
      cases q.1.2[q.2.1]? <;> rfl
    exact Computable.nat_rec Computable.fst (Computable.const []) hstep.to₂
  have hmain : Computable fun p : ℕ × List ℕ ↦ p.2.take p.1 := by
    refine hrec.of_eq fun p ↦ ?_
    rcases p with ⟨n, w⟩
    induction n with
    | zero => simp
    | succ k ih =>
      dsimp only at ih ⊢
      rw [ih]
      by_cases hk : k < w.length
      · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk]
      · rw [List.getElem?_eq_none (not_lt.mp hk)]
        dsimp only
        rw [List.take_of_length_le (not_lt.mp hk), List.take_of_length_le (by omega)]
  exact hmain.to₂

/-- Single-prefix candidate output for the parallel `semkond` race. -/
private def tryKond (φf φg φh : List ℕ → List ℕ) (w : List ℕ) (k : ℕ) : Option ℕ :=
  let branchOut : Option ℕ :=
    (firstNonZeroInt (φf w)).bind fun v ↦
      if v = 1 then (φg w)[k]? else if v = -1 then (φh w)[k]? else none
  match branchOut with
  | some c => some c
  | none =>
    ((φg w)[k + 3]?).bind fun cg ↦
      ((φh w)[k + 3]?).bind fun ch ↦
        let a := decodeInt cg
        let c := decodeInt ch
        if (a - c).natAbs ≤ 2 then some (encodeInt ((a + 4) / (8 : ℤ))) else none

private lemma computable_tryKond {φf φg φh : List ℕ → List ℕ}
    (hcf : Computable φf) (hcg : Computable φg) (hch : Computable φh) :
    Computable₂ (tryKond φf φg φh) := by
  have hfnz : Computable fun p : List ℕ × ℕ ↦ firstNonZeroInt (φf p.1) :=
    computable_firstNonZeroInt.comp (hcf.comp Computable.fst)
  have hbranch : Computable fun p : List ℕ × ℕ ↦
      (firstNonZeroInt (φf p.1)).bind fun v ↦
        if v = 1 then (φg p.1)[p.2]? else if v = -1 then (φh p.1)[p.2]? else none := by
    have h1 : ComputablePred fun q : (List ℕ × ℕ) × ℤ ↦ q.2 = 1 :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (1 : ℤ)))
    have hm1 : ComputablePred fun q : (List ℕ × ℕ) × ℤ ↦ q.2 = -1 :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const (-1 : ℤ)))
    have hgg : Computable fun q : (List ℕ × ℕ) × ℤ ↦ (φg q.1.1)[q.1.2]? :=
      Computable.list_getElem?.comp (hcg.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    have hgh : Computable fun q : (List ℕ × ℕ) × ℤ ↦ (φh q.1.1)[q.1.2]? :=
      Computable.list_getElem?.comp (hch.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)
    exact Computable.option_bind hfnz
      (computable_ite h1 hgg (computable_ite hm1 hgh (Computable.const none))).to₂
  have hclose_part : Computable fun p : List ℕ × ℕ ↦
      ((φg p.1)[p.2 + 3]?).bind fun cg ↦
        ((φh p.1)[p.2 + 3]?).bind fun ch ↦
          if (decodeInt cg - decodeInt ch).natAbs ≤ 2 then
            some (encodeInt ((decodeInt cg + 4) / (8 : ℤ)))
          else none := by
    have hgetg3 : Computable fun p : List ℕ × ℕ ↦ (φg p.1)[p.2 + 3]? :=
      Computable.list_getElem?.comp (hcg.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3))
    have hgeth3 : Computable fun q : (List ℕ × ℕ) × ℕ ↦ (φh q.1.1)[q.1.2 + 3]? :=
      Computable.list_getElem?.comp (hch.comp (Computable.fst.comp Computable.fst))
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 3))
    have ha : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦ decodeInt r.1.2 :=
      computable_decodeInt.comp (Computable.snd.comp Computable.fst)
    have hc : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦ decodeInt r.2 :=
      computable_decodeInt.comp Computable.snd
    have hle2 : ComputablePred fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        (decodeInt r.1.2 - decodeInt r.2).natAbs ≤ 2 :=
      Computable.computablePred
        (Primrec.nat_le.decide.to_comp.comp
          (primrec_int_natAbs.to_comp.comp (primrec_int_sub.to_comp.comp ha hc))
          (Computable.const 2))
    have havg : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        some (encodeInt ((decodeInt r.1.2 + 4) / (8 : ℤ))) :=
      Computable.option_some.comp
        (computable_encodeInt.comp
          ((computable_int_ediv_const 8 (by omega)).comp
            (primrec_int_add.to_comp.comp ha (Computable.const (4 : ℤ)))))
    exact Computable.option_bind hgetg3
      (Computable.option_bind hgeth3 (computable_ite hle2 havg (Computable.const none)).to₂).to₂
  have hmain : Computable fun p : List ℕ × ℕ ↦ tryKond φf φg φh p.1 p.2 := by
    refine (Computable.option_casesOn hbranch hclose_part
      (Computable.option_some.comp Computable.snd).to₂).of_eq fun p ↦ ?_
    dsimp only [tryKond]
    cases ((firstNonZeroInt (φf p.1)).bind fun v ↦
        if v = 1 then (φg p.1)[p.2]? else if v = -1 then (φh p.1)[p.2]? else none) <;> rfl
  exact hmain.to₂

/-- **Examples 2.2(6)**: continuous real conditional `semkond†₁ ∘ ⟨f, g, h⟩` is computable. -/
theorem isComputablePlotkin_semkond {X : Type*} {δX : Representation X}
    {f : X → PlotkinFlat Kleene} {g h : X → PlotkinFlat ℝ}
    (hf : IsComputablePlotkin δX kleeneRep f)
    (hg : IsComputablePlotkin δX realRep g) (hh : IsComputablePlotkin δX realRep h) :
    IsComputablePlotkin δX realRep
      (fun x ↦ PlotkinFlat.ext1 PlotkinFlat.semkond (f x) (g x) (h x)) := by
  obtain ⟨_, hFf, hrf⟩ := hf
  obtain ⟨φf, hcf, hmf, rfl⟩ := isType2Computable_iff.mp hFf
  obtain ⟨_, hFg, hrg⟩ := hg
  obtain ⟨φg, hcg, hmg, rfl⟩ := isType2Computable_iff.mp hFg
  obtain ⟨_, hFh, hrh⟩ := hh
  obtain ⟨φh, hch, hmh, rfl⟩ := isType2Computable_iff.mp hFh
  have htry_comp := computable_tryKond hcf hcg hch
  let findM : List ℕ → ℕ → Option ℕ := fun w k ↦
    firstTrue (fun w' m ↦ some (tryKond φf φg φh (w'.take m) k).isSome) w
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    (findM w k).bind fun m ↦ tryKond φf φg φh (w.take m) k
  have hfindM_comp : Computable₂ findM := by
    have hrec : Computable fun p : List ℕ × ℕ ↦
        firstTrueUp (fun w' m ↦ some (tryKond φf φg φh (w'.take m) p.2).isSome)
          p.1 p.1.length p.1.length := by
      have hidx : Computable fun q : (List ℕ × ℕ) × (ℕ × Option ℕ) ↦ q.1.1.length - 1 - q.2.1 :=
        Primrec.nat_sub.to_comp.comp
          (Primrec.nat_sub.to_comp.comp
            (Computable.list_length.comp (Computable.fst.comp Computable.fst))
            (Computable.const 1))
          (Computable.fst.comp Computable.snd)
      have htake : Computable fun q : (List ℕ × ℕ) × (ℕ × Option ℕ) ↦
          q.1.1.take (q.1.1.length - 1 - q.2.1) :=
        computable_list_take.comp hidx (Computable.fst.comp Computable.fst)
      have hbool : Computable fun q : (List ℕ × ℕ) × (ℕ × Option ℕ) ↦
          (tryKond φf φg φh (q.1.1.take (q.1.1.length - 1 - q.2.1)) q.1.2).isSome :=
        Primrec.option_isSome.to_comp.comp
          (htry_comp.comp htake (Computable.snd.comp Computable.fst))
      have hstep' : Computable fun q : (List ℕ × ℕ) × (ℕ × Option ℕ) ↦
          bif (tryKond φf φg φh (q.1.1.take (q.1.1.length - 1 - q.2.1)) q.1.2).isSome then
            some (q.1.1.length - 1 - q.2.1)
          else q.2.2 :=
        Computable.cond hbool (Computable.option_some.comp hidx)
          (Computable.snd.comp Computable.snd)
      exact (Computable.nat_rec (Computable.list_length.comp Computable.fst)
        (Computable.const none) hstep'.to₂).of_eq fun p ↦ by
          rw [firstTrueUp_def]
          congr 1; funext k prev
          cases (tryKond φf φg φh (p.1.take (p.1.length - 1 - k)) p.2).isSome <;> rfl
    have hmain : Computable fun p : List ℕ × ℕ ↦ findM p.1 p.2 := by
      refine hrec.of_eq fun p ↦ ?_
      rw [firstTrueUp_eq_firstTrueAux _ p.1 p.1.length p.1.length le_rfl, Nat.sub_self]
      rfl
    exact hmain.to₂
  have hstep_comp : Computable₂ step :=
    (Computable.option_bind hfindM_comp
      (htry_comp.comp
        (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂).to₂
  have htake_prefix : ∀ {u v : List ℕ} {m : ℕ}, u <+: v → m ≤ u.length → v.take m = u.take m := by
    intro u v m huv hm
    rcases huv with ⟨t, rfl⟩
    exact List.take_append_of_le_length hm
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.bind_eq_some_iff.mp hb with ⟨m, hm, hval⟩
    rw [firstTrue_eq_some_iff] at hm
    have hmv : findM v k = some m := by
      rw [firstTrue_eq_some_iff]
      refine ⟨lt_of_lt_of_le hm.1 huv.length_le, ?_, fun j hj ↦ ?_⟩
      · rw [htake_prefix huv (le_of_lt hm.1)]; exact hm.2.1
      · rw [htake_prefix huv (le_of_lt (lt_trans hj hm.1))]; exact hm.2.2 j hj
    rw [hmv, Option.bind_some, htake_prefix huv (le_of_lt hm.1)]
    exact hval
  have havg_x : ∀ (x : ℝ) (a : ℤ) (k : ℕ),
      |x - (a : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| ≤ (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) →
      |x - (((a + 4) / (8 : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro x a k hx
    set q : ℤ := (a + 4) / (8 : ℤ)
    have hdiv := Int.mul_ediv_add_emod (a + 4) (8 : ℤ)
    have hmod0 : 0 ≤ (a + 4) % 8 := Int.emod_nonneg _ (by omega)
    have hmod8 : (a + 4) % 8 < 8 := Int.emod_lt_of_pos _ (by omega)
    have hq_dist : |(a : ℝ) - (8 : ℝ) * (q : ℝ)| ≤ 4 := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 8 * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by
      have : -((k + 3 : ℕ) : ℤ) = -(k : ℤ) + (-3 : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num)]; norm_num; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := zpow_pos (by positivity) _
    have hmul : (q : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
        ((8 : ℝ) * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by rw [hpow]; ring
    rw [hmul]
    have htri : |x - 8 * (q : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| ≤
        |x - (a : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| +
          |((a : ℝ) - 8 * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| := by
      have : x - 8 * (q : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) =
          (x - (a : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))) +
            ((a : ℝ) - 8 * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_mul, abs_of_pos hpow_pos] at htri
    nlinarith
  have havg_y : ∀ (y : ℝ) (a c : ℤ) (k : ℕ),
      |y - (c : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| ≤ (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) →
      (a - c).natAbs ≤ 2 →
      |y - (((a + 4) / (8 : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(k : ℤ))| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro y a c k hy hac
    set q : ℤ := (a + 4) / (8 : ℤ)
    have hdiv := Int.mul_ediv_add_emod (a + 4) (8 : ℤ)
    have hmod0 : 0 ≤ (a + 4) % 8 := Int.emod_nonneg _ (by omega)
    have hmod8 : (a + 4) % 8 < 8 := Int.emod_lt_of_pos _ (by omega)
    have hq_dist : |(a : ℝ) - (8 : ℝ) * (q : ℝ)| ≤ 4 := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hacR : |(c : ℝ) - (a : ℝ)| ≤ 2 := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = 8 * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by
      have : -((k + 3 : ℕ) : ℤ) = -(k : ℤ) + (-3 : ℤ) := by omega
      rw [this, zpow_add₀ (by norm_num)]; norm_num; ring
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := zpow_pos (by positivity) _
    have hmul : (q : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) =
        ((8 : ℝ) * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by rw [hpow]; ring
    rw [hmul]
    have htri : |y - 8 * (q : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| ≤
        |y - (c : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| +
          |((c : ℝ) - (a : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| +
          |((a : ℝ) - 8 * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| := by
      have h1 : y - 8 * (q : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) =
          (y - (c : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))) +
            (((c : ℝ) - (a : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) +
              ((a : ℝ) - 8 * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))) := by ring
      rw [h1]
      have h2 := abs_add_le (((c : ℝ) - (a : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)))
        (((a : ℝ) - 8 * (q : ℝ)) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)))
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos hpow_pos] at htri
    nlinarith
  have htake_prefixWord : ∀ (p : ℕ → ℕ) (n m : ℕ), m ≤ n →
      (prefixWord p n).take m = prefixWord p m := fun p n m hmn ↦
    List.ext_getElem (by simp [hmn]) fun i _ _ ↦ by simp
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p u hup hnb ↦ ?_⟩
  have hnb' : Flat.bot ∉ PlotkinFlat.ext1 PlotkinFlat.semkond (f u) (g u) (h u) := hnb
  rw [PlotkinFlat.bot_mem_ext1_iff] at hnb'
  push Not at hnb'
  obtain ⟨hnbf, hnb_branch⟩ := hnb'
  obtain ⟨qf, hqf, b, hbf, hbq⟩ := hrf hup hnbf
  have hnb_b : Flat.bot ∉ PlotkinFlat.semkond b (g u) (h u) := hnb_branch b hbf
  cases b with
  | tt =>
    simp only [PlotkinFlat.semkond_tt] at hnb_b
    obtain ⟨qg, hqg, x, hxg, hxq⟩ := hrg hup hnb_b
    obtain ⟨Mf, hMf⟩ := firstNonZeroInt_of_kleene_tt hmf hqf hbq
    have hnot_m1 : ∀ m, firstNonZeroInt (φf (prefixWord p m)) ≠ some (-1) := fun m hm ↦ by
      have h1 := firstNonZeroInt_prefix
        (isPrefixMonotone_iff.mp hmf (prefixWord_isPrefix_iff.mpr (le_max_left m Mf))) hm
      have h2 := hMf (max m Mf) (le_max_right m Mf)
      rw [h1] at h2; cases h2
    have hex_m : ∀ k, ∃ m, (tryKond φf φg φh (prefixWord p m) k).isSome = true := fun k ↦ by
      obtain ⟨Mg, hMg⟩ := hmg.mem_evalWordMachine_iff_exists_getElem?.mp hqg k
      refine ⟨max Mf Mg, ?_⟩
      have h1 := hMf (max Mf Mg) (le_max_left Mf Mg)
      have h2 := hmg.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right Mf Mg)) hMg
      simp [tryKond, h1, h2]
    let m0 : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
    let out : ℕ → ℕ := fun k ↦
      (tryKond φf φg φh (prefixWord p (m0 k)) k).get (Nat.find_spec (hex_m k))
    have hstep_out : ∀ k, ∃ n, step (prefixWord p n) k = some (out k) := fun k ↦ by
      refine ⟨m0 k + 1, ?_⟩
      have hft : findM (prefixWord p (m0 k + 1)) k = some (m0 k) := by
        rw [firstTrue_eq_some_iff]
        refine ⟨by simp, ?_, fun j hj ↦ ?_⟩
        · rw [htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
          exact congrArg some (Nat.find_spec (hex_m k))
        · rw [htake_prefixWord p (m0 k + 1) j (by omega)]
          have hfalse : (tryKond φf φg φh (prefixWord p j) k).isSome = false :=
            Bool.eq_false_iff.mpr (Nat.find_min (hex_m k) hj)
          rw [hfalse]
      simp only [step, hft, Option.bind_some, htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
      exact (Option.some_get _).symm
    refine ⟨out, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr hstep_out,
      x, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.tt, hbf, hxg⟩, mem_realRep_iff.mpr fun k ↦ ?_⟩
    have htry_eq : tryKond φf φg φh (prefixWord p (m0 k)) k = some (out k) :=
      (Option.some_get _).symm
    dsimp only [tryKond] at htry_eq
    cases hbr : ((firstNonZeroInt (φf (prefixWord p (m0 k)))).bind fun v ↦
        if v = 1 then (φg (prefixWord p (m0 k)))[k]?
        else if v = -1 then (φh (prefixWord p (m0 k)))[k]?
        else none) with
    | some c =>
      rw [hbr] at htry_eq; cases htry_eq
      rcases Option.bind_eq_some_iff.mp hbr with ⟨v, hv, hres⟩
      by_cases hv1 : v = 1
      · subst hv1; simp only [↓reduceIte] at hres
        have hcylg := (hmg.mem_evalWordMachine_iff.mp hqg).2 (m0 k)
        obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hres
        have hqgk := PiNat.mem_wordCylinder_iff.mp hcylg k hklen
        rw [hval] at hqgk
        have hx := mem_realRep_iff.mp hxq k
        simpa [intStream_apply, hqgk] using hx
      · by_cases hvm1 : v = -1
        · exact absurd (hvm1 ▸ hv) (hnot_m1 (m0 k))
        · simp [hv1, hvm1] at hres
    | none =>
      rw [hbr] at htry_eq
      rcases Option.bind_eq_some_iff.mp htry_eq with ⟨cg, hcg', hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨ch, _, hif⟩
      split_ifs at hif with hac
      have hout_k : out k = encodeInt ((decodeInt cg + 4) / (8 : ℤ)) := (Option.some.inj hif).symm
      rw [intStream_apply, hout_k]
      have hcylg := (hmg.mem_evalWordMachine_iff.mp hqg).2 (m0 k)
      obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hcg'
      have hqgk := PiNat.mem_wordCylinder_iff.mp hcylg (k + 3) hklen
      rw [hval] at hqgk
      have hx3 := mem_realRep_iff.mp hxq (k + 3)
      rw [intStream_apply, hqgk] at hx3
      simpa using havg_x x (decodeInt cg) k hx3
  | ff =>
    simp only [PlotkinFlat.semkond_ff] at hnb_b
    obtain ⟨qh, hqh, y, hyh, hyq⟩ := hrh hup hnb_b
    obtain ⟨Mf, hMf⟩ := firstNonZeroInt_of_kleene_ff hmf hqf hbq
    have hnot_1 : ∀ m, firstNonZeroInt (φf (prefixWord p m)) ≠ some 1 := fun m hm ↦ by
      have h1 := firstNonZeroInt_prefix
        (isPrefixMonotone_iff.mp hmf (prefixWord_isPrefix_iff.mpr (le_max_left m Mf))) hm
      have h2 := hMf (max m Mf) (le_max_right m Mf)
      rw [h1] at h2; cases h2
    have hex_m : ∀ k, ∃ m, (tryKond φf φg φh (prefixWord p m) k).isSome = true := fun k ↦ by
      obtain ⟨Mh, hMh⟩ := hmh.mem_evalWordMachine_iff_exists_getElem?.mp hqh k
      refine ⟨max Mf Mh, ?_⟩
      have h1 := hMf (max Mf Mh) (le_max_left Mf Mh)
      have h2 := hmh.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right Mf Mh)) hMh
      simp [tryKond, h1, h2]
    let m0 : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
    let out : ℕ → ℕ := fun k ↦
      (tryKond φf φg φh (prefixWord p (m0 k)) k).get (Nat.find_spec (hex_m k))
    have hstep_out : ∀ k, ∃ n, step (prefixWord p n) k = some (out k) := fun k ↦ by
      refine ⟨m0 k + 1, ?_⟩
      have hft : findM (prefixWord p (m0 k + 1)) k = some (m0 k) := by
        rw [firstTrue_eq_some_iff]
        refine ⟨by simp, ?_, fun j hj ↦ ?_⟩
        · rw [htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
          exact congrArg some (Nat.find_spec (hex_m k))
        · rw [htake_prefixWord p (m0 k + 1) j (by omega)]
          have hfalse : (tryKond φf φg φh (prefixWord p j) k).isSome = false :=
            Bool.eq_false_iff.mpr (Nat.find_min (hex_m k) hj)
          rw [hfalse]
      simp only [step, hft, Option.bind_some, htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
      exact (Option.some_get _).symm
    refine ⟨out, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr hstep_out,
      y, PlotkinFlat.val_mem_ext1_iff.mpr ⟨.ff, hbf, hyh⟩, mem_realRep_iff.mpr fun k ↦ ?_⟩
    have htry_eq : tryKond φf φg φh (prefixWord p (m0 k)) k = some (out k) :=
      (Option.some_get _).symm
    dsimp only [tryKond] at htry_eq
    cases hbr : ((firstNonZeroInt (φf (prefixWord p (m0 k)))).bind fun v ↦
        if v = 1 then (φg (prefixWord p (m0 k)))[k]?
        else if v = -1 then (φh (prefixWord p (m0 k)))[k]?
        else none) with
    | some c =>
      rw [hbr] at htry_eq; cases htry_eq
      rcases Option.bind_eq_some_iff.mp hbr with ⟨v, hv, hres⟩
      by_cases hv1 : v = 1
      · exact absurd (hv1 ▸ hv) (hnot_1 (m0 k))
      · by_cases hvm1 : v = -1
        · subst hvm1; simp only [hv1, ↓reduceIte] at hres
          have hcylh := (hmh.mem_evalWordMachine_iff.mp hqh).2 (m0 k)
          obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hres
          have hqhk := PiNat.mem_wordCylinder_iff.mp hcylh k hklen
          rw [hval] at hqhk
          have hy := mem_realRep_iff.mp hyq k
          simpa [intStream_apply, hqhk] using hy
        · simp [hv1, hvm1] at hres
    | none =>
      rw [hbr] at htry_eq
      rcases Option.bind_eq_some_iff.mp htry_eq with ⟨cg, _, hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨ch, hch', hif⟩
      split_ifs at hif with hac
      have hout_k : out k = encodeInt ((decodeInt cg + 4) / (8 : ℤ)) := (Option.some.inj hif).symm
      rw [intStream_apply, hout_k]
      have hcylh := (hmh.mem_evalWordMachine_iff.mp hqh).2 (m0 k)
      obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hch'
      have hqhk := PiNat.mem_wordCylinder_iff.mp hcylh (k + 3) hklen
      rw [hval] at hqhk
      have hy3 := mem_realRep_iff.mp hyq (k + 3)
      rw [intStream_apply, hqhk] at hy3
      simpa using havg_y y (decodeInt cg) (decodeInt ch) k hy3 hac
  | uu =>
    simp only [PlotkinFlat.semkond_uu_def] at hnb_b
    split_ifs at hnb_b with hsing
    · have ⟨z, hgz, hhz⟩ := hsing
      have hnbg : Flat.bot ∉ (g u).carrier := by rw [hgz]; intro hb; cases hb
      have hnbh : Flat.bot ∉ (h u).carrier := by rw [hhz]; intro hb; cases hb
      obtain ⟨qg, hqg, xg, hxg, hxqg⟩ := hrg hup hnbg
      obtain ⟨qh, hqh, xh, hxh, hxqh⟩ := hrh hup hnbh
      have hxg_eq : xg = z := by
        change Flat.val xg ∈ g u at hxg
        rw [hgz] at hxg; exact Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hxg)
      have hxh_eq : xh = z := by
        change Flat.val xh ∈ h u at hxh
        rw [hhz] at hxh; exact Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hxh)
      rw [hxg_eq] at hxg hxqg
      rw [hxh_eq] at hxh hxqh
      have hnone : ∀ m, firstNonZeroInt (φf (prefixWord p m)) = none :=
        firstNonZeroInt_of_kleene_uu hmf hqf hbq
      have hex_m : ∀ k, ∃ m, (tryKond φf φg φh (prefixWord p m) k).isSome = true := fun k ↦ by
        obtain ⟨Mg, hMg⟩ := hmg.mem_evalWordMachine_iff_exists_getElem?.mp hqg (k + 3)
        obtain ⟨Mh, hMh⟩ := hmh.mem_evalWordMachine_iff_exists_getElem?.mp hqh (k + 3)
        refine ⟨max Mg Mh, ?_⟩
        have hg' := hmg.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_left Mg Mh)) hMg
        have hh' := hmh.getElem?_eq_some (prefixWord_isPrefix_iff.mpr (le_max_right Mg Mh)) hMh
        have hzg := mem_realRep_iff.mp hxqg (k + 3)
        have hzh := mem_realRep_iff.mp hxqh (k + 3)
        have hdiff : |(intStream qg (k + 3) : ℝ) - (intStream qh (k + 3) : ℝ)| ≤ 2 := by
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := zpow_pos (by positivity) _
          have htri : |((intStream qg (k + 3) : ℝ) - (intStream qh (k + 3) : ℝ)) *
              (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))| ≤ 2 * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) := by
            have heq : ((intStream qg (k + 3) : ℝ) - (intStream qh (k + 3) : ℝ)) *
                (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) =
                (z - (intStream qh (k + 3) : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))) -
                (z - (intStream qg (k + 3) : ℝ) * (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ))) := by ring
            rw [heq]
            exact (abs_sub _ _).trans (by linarith)
          rw [abs_mul, abs_of_pos hpow] at htri
          nlinarith
        have hnatAbs : (intStream qg (k + 3) - intStream qh (k + 3)).natAbs ≤ 2 := by
          have hcast : ((intStream qg (k + 3) - intStream qh (k + 3)).natAbs : ℝ) =
              |(intStream qg (k + 3) : ℝ) - (intStream qh (k + 3) : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
          rw [← hcast] at hdiff
          exact_mod_cast hdiff
        simp only [tryKond, hnone, Option.bind_none, hg', hh', Option.bind_some]
        simp only [intStream_apply] at hnatAbs
        simp [hnatAbs]
      let m0 : ℕ → ℕ := fun k ↦ Nat.find (hex_m k)
      let out : ℕ → ℕ := fun k ↦
        (tryKond φf φg φh (prefixWord p (m0 k)) k).get (Nat.find_spec (hex_m k))
      have hstep_out : ∀ k, ∃ n, step (prefixWord p n) k = some (out k) := fun k ↦ by
        refine ⟨m0 k + 1, ?_⟩
        have hft : findM (prefixWord p (m0 k + 1)) k = some (m0 k) := by
          rw [firstTrue_eq_some_iff]
          refine ⟨by simp, ?_, fun j hj ↦ ?_⟩
          · rw [htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
            exact congrArg some (Nat.find_spec (hex_m k))
          · rw [htake_prefixWord p (m0 k + 1) j (by omega)]
            have hfalse : (tryKond φf φg φh (prefixWord p j) k).isSome = false :=
              Bool.eq_false_iff.mpr (Nat.find_min (hex_m k) hj)
            rw [hfalse]
        simp only [step, hft, Option.bind_some,
          htake_prefixWord p (m0 k + 1) (m0 k) (Nat.le_succ _)]
        exact (Option.some_get _).symm
      have hmemz : Flat.val z ∈ PlotkinFlat.ext1 PlotkinFlat.semkond (f u) (g u) (h u) := by
        refine PlotkinFlat.val_mem_ext1_iff.mpr ⟨.uu, hbf, ?_⟩
        dsimp only [PlotkinFlat.semkond_tt, PlotkinFlat.semkond_ff, PlotkinFlat.semkond_uu_def]
        split_ifs
        have hchoose := Classical.choose_spec hsing
        have hzeq : Classical.choose hsing = z := by
          have : PlotkinFlat.pure (Classical.choose hsing) = PlotkinFlat.pure z :=
            hchoose.1.symm.trans hgz
          have hmem : Flat.val z ∈ PlotkinFlat.pure (Classical.choose hsing) :=
            this ▸ PlotkinFlat.mem_pure_iff.mpr rfl
          exact (Flat.val.inj (PlotkinFlat.mem_pure_iff.mp hmem)).symm
        simp [hzeq]
      refine ⟨out, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr hstep_out,
        z, hmemz, mem_realRep_iff.mpr fun k ↦ ?_⟩
      have htry_eq : tryKond φf φg φh (prefixWord p (m0 k)) k = some (out k) :=
        (Option.some_get _).symm
      simp only [tryKond, hnone, Option.bind_none] at htry_eq
      rcases Option.bind_eq_some_iff.mp htry_eq with ⟨cg, hcg', hrest⟩
      rcases Option.bind_eq_some_iff.mp hrest with ⟨ch, _, hif⟩
      split_ifs at hif with hac
      have hout_k : out k = encodeInt ((decodeInt cg + 4) / (8 : ℤ)) := (Option.some.inj hif).symm
      rw [intStream_apply, hout_k]
      have hcylg := (hmg.mem_evalWordMachine_iff.mp hqg).2 (m0 k)
      obtain ⟨hklen, hval⟩ := List.getElem?_eq_some_iff.mp hcg'
      have hqgk := PiNat.mem_wordCylinder_iff.mp hcylg (k + 3) hklen
      rw [hval] at hqgk
      have hx3 := mem_realRep_iff.mp hxqg (k + 3)
      rw [intStream_apply, hqgk] at hx3
      simpa using havg_x z (decodeInt cg) k hx3
    · exact False.elim (hnb_b rfl)

end Papers.arxiv_1608_05787
