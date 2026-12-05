module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dana Angluin, Udi Boker, Dana Fisman,
   "Families of DFAs as Acceptors of $\omega$-Regular Languages", arXiv:1612.08154,
   https://arxiv.org/abs/1612.08154, DOI: https://doi.org/10.23638/LMCS-14(1:15)2018. Original
   paper copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_08154.ComplexityProd
public import Papers.arxiv_1612_08154.ComplexityNLMem
import CslibFrontier.Computability.Complexity.Problems.STCON.Header
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Tactic.Linarith

/-!
# Theorem 3 and Proposition 2: `NL`-Completeness of FDFA Decision Problems

This file formalizes **Theorem 3 (`thm:non-emptiness`, `main.tex:460-471`)** and
**Proposition 2 (`prop:containment`, `main.tex:473-478`)** of Angluin, Boker, and Fisman
(`arXiv:1612.08154`):

- Non-emptiness, emptiness, and universality of FDFAs are `NL`-complete under logarithmic-space
  many-one reductions.
- Containment and equality of saturated FDFAs are `NL`-complete under logarithmic-space many-one
  reductions.

## Main definitions

- `Papers.arxiv_1612_08154.fdfaEmptiness`: the FDFA emptiness problem.
- `Papers.arxiv_1612_08154.fdfaUniversality`: the FDFA universality problem.
- `Papers.arxiv_1612_08154.SatFinFDFAPair`: same-alphabet pair of saturated concrete FDFAs.
- `Papers.arxiv_1612_08154.encSatFinFDFAPair`: injective encoding of `SatFinFDFAPair`.
- `Papers.arxiv_1612_08154.saturatedFdfaContainment`: containment of saturated FDFAs.
- `Papers.arxiv_1612_08154.saturatedFdfaEquality`: equality of saturated FDFAs.

## Main results

- `Papers.arxiv_1612_08154.fdfaNonEmptiness_NL_complete`,
  `Papers.arxiv_1612_08154.fdfaEmptiness_NL_complete`,
  `Papers.arxiv_1612_08154.fdfaUniversality_NL_complete`: **Theorem 3**.
- `Papers.arxiv_1612_08154.saturatedFdfaContainment_NL_complete`,
  `Papers.arxiv_1612_08154.saturatedFdfaEquality_NL_complete`: **Proposition 2**.
-/

namespace Papers.arxiv_1612_08154

open Cslib Cslib.Automata Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.CounterProgram
open _root_.Turing.CounterProgram.Expr _root_.Turing.CounterProgram.Instr
open _root_.Turing.MultiTapeTM.Encodings

public section

/-! ### Problem statements -/

/-- **FDFA emptiness problem (`thm:non-emptiness`, `main.tex:460-471`)**:
`F ∈ fdfaEmptiness` iff `L(F) = ∅`. -/
@[expose] public def fdfaEmptiness : Set FinFDFA :=
  { F | F.toFDFA.language = ∅ }

/-- **FDFA universality problem (`thm:non-emptiness`, `main.tex:460-471`)**:
`F ∈ fdfaUniversality` iff `L(F) = Set.univ`. -/
@[expose] public def fdfaUniversality : Set FinFDFA :=
  { F | F.toFDFA.language = Set.univ }

/-- A pair of concrete finite FDFAs over a shared alphabet, both of which are saturated. -/
@[ext] public structure SatFinFDFAPair where
  /-- Underlying pair of same-alphabet concrete FDFAs. -/
  pair : FinFDFAPair
  /-- Saturation of the first FDFA. -/
  hsat₁ : pair.F₁.toFDFA.IsSaturated
  /-- Saturation of the second FDFA. -/
  hsat₂ : pair.sndFDFA.IsSaturated

/-- Injective encoding of `SatFinFDFAPair`, reusing `encFinFDFAPair` on the underlying pair. -/
@[expose] public def encSatFinFDFAPair : SatFinFDFAPair ↪ List Bool :=
  ⟨fun P => encFinFDFAPair P.pair, fun _ _ h => SatFinFDFAPair.ext (encFinFDFAPair.injective h)⟩

/-- Evaluation of `encSatFinFDFAPair`. -/
public theorem encSatFinFDFAPair_apply (P : SatFinFDFAPair) :
    encSatFinFDFAPair P = encFinFDFAPair P.pair := rfl

/-- **Saturated FDFA containment problem (`prop:containment`, `main.tex:473-478`)**:
`P ∈ saturatedFdfaContainment` iff `L(F₁) ⊆ L(F₂)`. -/
@[expose] public def saturatedFdfaContainment : Set SatFinFDFAPair :=
  { P | P.pair.F₁.toFDFA.language ⊆ P.pair.sndFDFA.language }

/-- **Saturated FDFA equality problem (`prop:containment`, `main.tex:473-478`)**:
`P ∈ saturatedFdfaEquality` iff `L(F₁) = L(F₂)`. -/
@[expose] public def saturatedFdfaEquality : Set SatFinFDFAPair :=
  { P | P.pair.F₁.toFDFA.language = P.pair.sndFDFA.language }

/-! ### `NL` membership for Theorem 3 and Proposition 2 -/

private theorem fdfaEmptiness_eq_compl : fdfaEmptiness = fdfaNonEmptinessᶜ := by
  ext F
  simp only [fdfaEmptiness, Set.mem_compl_iff, Set.mem_ofPred_eq, mem_fdfaNonEmptiness_iff,
    Set.not_nonempty_iff_eq_empty]

private theorem mem_fdfaUniversality_iff (F : FinFDFA) :
    F ∈ fdfaUniversality ↔ F.compl ∈ fdfaEmptiness := by
  simp only [fdfaUniversality, fdfaEmptiness, Set.mem_ofPred_eq, FinFDFA.language_compl]
  exact Set.compl_empty_iff.symm

/-- Emptiness for FDFAs is in `NL`. -/
public theorem fdfaEmptiness_mem_NL : fdfaEmptiness ∈ Cslib.Complexity.NL encFinFDFA := by
  rw [fdfaEmptiness_eq_compl]
  exact compl_mem_NL fdfaNonEmptiness_mem_NL

/-- Universality for FDFAs is in `NL`. -/
public theorem fdfaUniversality_mem_NL : fdfaUniversality ∈ Cslib.Complexity.NL encFinFDFA :=
  LogSpaceReducible.mem_NL
    ⟨FinFDFA.compl, finFDFA_compl_logSpace, mem_fdfaUniversality_iff⟩
    fdfaEmptiness_mem_NL

private theorem complSnd_sndFDFA_spec (P : FinFDFAPair) (hsat : P.sndFDFA.IsSaturated) :
    P.complSnd.sndFDFA.IsSaturated ∧ P.complSnd.sndFDFA.language = P.sndFDFA.languageᶜ := by
  rcases P with ⟨F₁, F₂, hα⟩
  rcases F₂ with ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
  dsimp only at hα
  subst hα
  have h := finFDFA_compl_correct ⟨F₁.alpha, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
  exact ⟨h.1.mpr hsat, h.2.2⟩

private theorem mem_saturatedFdfaContainment_iff (P : SatFinFDFAPair) :
    P ∈ saturatedFdfaContainment ↔ P.pair.complSnd.inter ∈ fdfaEmptiness := by
  have hc := complSnd_sndFDFA_spec P.pair P.hsat₂
  have hi := FinFDFAPair.finFDFA_inter_correct P.pair.complSnd P.hsat₁ hc.1
  simp only [saturatedFdfaContainment, fdfaEmptiness, Set.mem_ofPred_eq, hi.2.2, hc.2]
  change P.pair.F₁.toFDFA.language ⊆ P.pair.sndFDFA.language ↔
    P.pair.F₁.toFDFA.language ∩ P.pair.sndFDFA.languageᶜ = ∅
  rw [← Set.sdiff_eq, Set.sdiff_eq_empty]

private def SatFinFDFAPair.swap (P : SatFinFDFAPair) : SatFinFDFAPair where
  pair := P.pair.swap
  hsat₁ := by
    rcases P with ⟨⟨F₁, F₂, hα⟩, _, h2⟩
    rcases F₂ with ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
    dsimp only at hα
    subst hα
    exact h2
  hsat₂ := by
    rcases P with ⟨⟨F₁, F₂, hα⟩, h1, _⟩
    rcases F₂ with ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
    dsimp only at hα
    subst hα
    exact h1

private theorem mem_saturatedFdfaContainment_swap_iff (P : SatFinFDFAPair) :
    P.swap ∈ saturatedFdfaContainment ↔ P.pair.sndFDFA.language ⊆ P.pair.F₁.toFDFA.language := by
  rcases P with ⟨⟨F₁, F₂, hα⟩, _, _⟩
  rcases F₂ with ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
  dsimp only at hα
  subst hα
  rfl

/-- Containment for saturated FDFAs is in `NL`. -/
public theorem saturatedFdfaContainment_mem_NL :
    saturatedFdfaContainment ∈ Cslib.Complexity.NL encSatFinFDFAPair := by
  have hpair : ComputableInLogSpace (fun P : SatFinFDFAPair => P.pair)
      encSatFinFDFAPair encFinFDFAPair :=
    ComputableInLogSpace.of_eq fun _ => rfl
  refine LogSpaceReducible.mem_NL
    ⟨fun P => P.pair.complSnd.inter,
      (FinFDFAPair.finFDFA_inter_logSpace.comp FinFDFAPair.complSnd_logSpace).comp hpair,
      mem_saturatedFdfaContainment_iff⟩
    fdfaEmptiness_mem_NL

/-- Equality for saturated FDFAs is in `NL`. -/
public theorem saturatedFdfaEquality_mem_NL :
    saturatedFdfaEquality ∈ Cslib.Complexity.NL encSatFinFDFAPair := by
  have hswap : ComputableInLogSpace SatFinFDFAPair.swap encSatFinFDFAPair encSatFinFDFAPair :=
    (FinFDFAPair.swap_logSpace.comp
      (ComputableInLogSpace.of_eq (f := SatFinFDFAPair.pair) fun _ => rfl)).congr fun _ => rfl
  have hrev : { P : SatFinFDFAPair | P.swap ∈ saturatedFdfaContainment } ∈
      Cslib.Complexity.NL encSatFinFDFAPair :=
    LogSpaceReducible.mem_NL ⟨SatFinFDFAPair.swap, hswap, fun _ => Iff.rfl⟩
      saturatedFdfaContainment_mem_NL
  have heq : saturatedFdfaEquality =
      saturatedFdfaContainment ∩ { P : SatFinFDFAPair | P.swap ∈ saturatedFdfaContainment } := by
    ext P
    change P.pair.F₁.toFDFA.language = P.pair.sndFDFA.language ↔
      P.pair.F₁.toFDFA.language ⊆ P.pair.sndFDFA.language ∧ P.swap ∈ saturatedFdfaContainment
    rw [mem_saturatedFdfaContainment_swap_iff]
    exact Set.Subset.antisymm_iff
  rw [heq]
  exact inter_mem_NL saturatedFdfaContainment_mem_NL hrev

/-! ### Saturated reduction from `STCON` to `fdfaNonEmptiness` -/

/-- Saturated concrete FDFA encoding reachability in a directed graph `I : STCONInstance`:
vertices `0 .. I.n - 1`, absorbing accepting state `I.n`, and absorbing dead state `I.n + 1`,
with trivial 1-state progress DFAs accepting iff the leading state is `I.n`. -/
private def stconToFinFDFA (I : STCONInstance) : FinFDFA where
  alpha := I.n
  n := I.n + 2
  k := 1
  halpha := I.n_pos
  hn := by omega
  hk := by decide
  initQ := if I.s = I.t then ⟨I.n, by omega⟩ else ⟨I.s.val, by omega⟩
  trQ q a :=
    if hq : q.val < I.n then
      if I.adj ⟨q.val, hq⟩ a then
        if a = I.t then ⟨I.n, by omega⟩ else ⟨a.val, by omega⟩
      else ⟨I.n + 1, by omega⟩
    else q
  initP _ := ⟨0, by decide⟩
  trP _ _ _ := ⟨0, by decide⟩
  accP q _ := decide (q.val = I.n)

private theorem stconToFinFDFA_mtr_acc (I : STCONInstance)
    (w : List (Fin (stconToFinFDFA I).alpha)) :
    (stconToFinFDFA I).toFDFA.leading.mtr ⟨I.n, by simp [stconToFinFDFA]⟩ w =
      ⟨I.n, by simp [stconToFinFDFA]⟩ := by
  induction w with
  | nil => exact FLTS.mtr_nil_eq
  | cons a w ih =>
    change (stconToFinFDFA I).toFDFA.leading.mtr
      ((stconToFinFDFA I).trQ ⟨I.n, by simp [stconToFinFDFA]⟩ a) w = _
    have htr : (stconToFinFDFA I).trQ ⟨I.n, by simp [stconToFinFDFA]⟩ a =
        ⟨I.n, by simp [stconToFinFDFA]⟩ := by
      simp [stconToFinFDFA]
    rw [htr]
    exact ih

private theorem stconToFinFDFA_accepts_iff (I : STCONInstance)
    (p : UpPair (Fin (stconToFinFDFA I).alpha)) :
    (stconToFinFDFA I).toFDFA.Accepts p ↔
      ∃ m : ℕ, ((stconToFinFDFA I).toFDFA.leading.mtr (stconToFinFDFA I).initQ
        (p.toOmegaSequence.extract 0 m)).val = I.n := by
  let Q := (stconToFinFDFA I).toFDFA.leading
  set xy := daNormalize Q p
  have hacc : (stconToFinFDFA I).toFDFA.Accepts p ↔
      (Q.mtr (stconToFinFDFA I).initQ xy.pre).val = I.n := by
    rw [FDFA.accepts_iff]
    change decide ((Q.mtr (stconToFinFDFA I).initQ xy.pre).val = I.n) = true ↔ _
    exact decide_eq_true_iff
  rw [hacc]
  have hw : xy.toOmegaSequence = p.toOmegaSequence := daNormalize_toOmegaSequence Q p
  constructor
  · intro hq
    refine ⟨xy.pre.length, ?_⟩
    have hex : p.toOmegaSequence.extract 0 xy.pre.length = xy.pre := by
      rw [← hw]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hlen : i < xy.pre.length := by simpa using hi
      rw [ωSequence.get_extract (by omega), Nat.zero_add]
      exact xy.toOmegaSequence_lt hlen
    rw [hex]
    exact hq
  · rintro ⟨m, hm⟩
    have hper_pos : 0 < xy.per.length := xy.per_length_pos
    have hmle : m ≤ xy.pre.length + m * xy.per.length := by
      have : m ≤ m * xy.per.length := Nat.le_mul_of_pos_right m hper_pos
      omega
    have hex_long : p.toOmegaSequence.extract 0 (xy.pre.length + m * xy.per.length) =
        xy.pre ++ repeatWord xy.per m := by
      rw [← hw]
      have hlen_rhs : (xy.pre ++ repeatWord xy.per m).length =
          xy.pre.length + m * xy.per.length := by
        simp [length_repeatWord]
      refine List.ext_getElem (by simp [hlen_rhs]) fun i hi _ => ?_
      have hi_lt : i < xy.pre.length + m * xy.per.length := by simpa using hi
      rw [ωSequence.get_extract (by omega), Nat.zero_add]
      by_cases hlt : i < xy.pre.length
      · rw [List.getElem_append_left hlt]
        exact xy.toOmegaSequence_lt hlt
      · rw [List.getElem_append_right (by omega)]
        have hi' : i - xy.pre.length < (repeatWord xy.per m).length := by
          simp [length_repeatWord]; omega
        rw [getElem_repeatWord xy.per_ne_nil m (i - xy.pre.length) hi']
        have hge : xy.pre.length ≤ i := by omega
        exact xy.toOmegaSequence_ge hge
    have hsplit : p.toOmegaSequence.extract 0 (xy.pre.length + m * xy.per.length) =
        p.toOmegaSequence.extract 0 m ++
          p.toOmegaSequence.extract m (xy.pre.length + m * xy.per.length) := by
      refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
      have hi_lt : i < xy.pre.length + m * xy.per.length := by simpa using hi
      rw [ωSequence.get_extract (by omega), Nat.zero_add]
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simp; omega), ωSequence.get_extract (by omega),
          Nat.zero_add]
      · rw [List.getElem_append_right (by simp; omega)]
        have hlen_m : (p.toOmegaSequence.extract 0 m).length = m := by simp
        rw [ωSequence.get_extract (by omega)]
        congr 1; omega
    have hacc_long : Q.mtr (stconToFinFDFA I).initQ (xy.pre ++ repeatWord xy.per m) =
        ⟨I.n, by simp [stconToFinFDFA]⟩ := by
      rw [← hex_long, hsplit, FLTS.mtr_append_eq]
      have hfin : Q.mtr (stconToFinFDFA I).initQ (p.toOmegaSequence.extract 0 m) =
          ⟨I.n, by simp [stconToFinFDFA]⟩ := Fin.ext hm
      rw [hfin]
      exact stconToFinFDFA_mtr_acc I _
    have hloop : Q.mtr (Q.mtr (stconToFinFDFA I).initQ xy.pre) xy.per =
        Q.mtr (stconToFinFDFA I).initQ xy.pre :=
      daNormalize_mtr_per Q p
    have hrep : ∀ c, Q.mtr (Q.mtr (stconToFinFDFA I).initQ xy.pre) (repeatWord xy.per c) =
        Q.mtr (stconToFinFDFA I).initQ xy.pre := by
      intro c
      rw [mtr_repeatWord]
      induction c with
      | zero => rfl
      | succ c ih => rw [Function.iterate_succ_apply', ih, hloop]
    rw [FLTS.mtr_append_eq, hrep m] at hacc_long
    exact congrArg Fin.val hacc_long

private theorem isSaturated_stconToFinFDFA (I : STCONInstance) :
    (stconToFinFDFA I).toFDFA.IsSaturated := by
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ heq
  rw [FDFA.mem_language, FDFA.mem_language, stconToFinFDFA_accepts_iff, stconToFinFDFA_accepts_iff,
    heq]

private theorem stconToFinFDFA_mem_iff (I : STCONInstance) :
    stconToFinFDFA I ∈ fdfaNonEmptiness ↔ I ∈ STCON := by
  set F := stconToFinFDFA I
  rw [mem_fdfaNonEmptiness_iff, FDFA.nonempty_iff, mem_STCON]
  constructor
  · rintro ⟨q, x, y, _, hqx, _, hacc⟩
    have hqn : q.val = I.n := by
      have : decide (q.val = I.n) = true := hacc
      exact of_decide_eq_true this
    have hreach : ∀ u : List (Fin F.alpha),
        ((F.toFDFA.leading.mtr F.initQ u).val = I.n → Relation.ReflTransGen I.Adj I.s I.t) ∧
        (∀ h : (F.toFDFA.leading.mtr F.initQ u).val < I.n,
          Relation.ReflTransGen I.Adj I.s ⟨(F.toFDFA.leading.mtr F.initQ u).val, h⟩) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        simp only [FLTS.mtr_nil_eq, F, stconToFinFDFA]
        by_cases hst : I.s = I.t
        · simp only [hst, ↓reduceIte]
          exact ⟨fun _ => .refl, fun h => absurd h (Nat.lt_irrefl _)⟩
        · simp only [hst, ↓reduceIte]
          exact ⟨fun h => absurd h (ne_of_lt I.s.isLt), fun _ => .refl⟩
      | append_singleton u a ih =>
        rw [FLTS.mtr_append_eq]
        set r := F.toFDFA.leading.mtr F.initQ u
        have hstep : F.toFDFA.leading.mtr r [a] = F.trQ r a := rfl
        rw [hstep]
        constructor
        · intro htr
          by_cases hr : r.val < I.n
          · have hsr : Relation.ReflTransGen I.Adj I.s ⟨r.val, hr⟩ := ih.2 hr
            simp only [F, stconToFinFDFA, hr, ↓reduceDIte] at htr
            split_ifs at htr with hadj hat
            · subst hat
              exact Relation.ReflTransGen.tail hsr hadj
            · exact absurd htr (ne_of_lt a.isLt)
            · change I.n + 1 = I.n at htr; omega
          · by_cases hrn : r.val = I.n
            · exact ih.1 hrn
            · have hrd : r = ⟨I.n + 1, by simp [F, stconToFinFDFA]⟩ := by
                apply Fin.ext
                change r.val = I.n + 1
                have := r.isLt; simp [F, stconToFinFDFA] at this; omega
              rw [hrd] at htr
              simp only [F, stconToFinFDFA] at htr
              split_ifs at htr <;> change _ = I.n at htr <;> omega
        · intro htr
          by_cases hr : r.val < I.n
          · have hsr : Relation.ReflTransGen I.Adj I.s ⟨r.val, hr⟩ := ih.2 hr
            have htr' := htr
            simp only [F, stconToFinFDFA, hr, ↓reduceDIte] at htr'
            split_ifs at htr' with hadj hat
            · change I.n < I.n at htr'; omega
            · have hval : (F.trQ r a).val = a.val := by
                simp only [F, stconToFinFDFA, hr, ↓reduceDIte, hadj, ↓reduceIte, hat]
              have hfin : (⟨(F.trQ r a).val, htr⟩ : Fin I.n) = a := Fin.ext hval
              rw [hfin]
              exact Relation.ReflTransGen.tail hsr hadj
            · change I.n + 1 < I.n at htr'; omega
          · have hval : (F.trQ r a).val = r.val := by
              simp only [F, stconToFinFDFA, hr, ↓reduceDIte]
            omega
    have hqx' : F.toFDFA.leading.mtr F.initQ x = q := hqx
    exact (hreach x).1 (by rw [hqx']; exact hqn)
  · intro hpath
    have hFn : F.n = I.n + 2 := rfl
    have hex : ∀ u : Fin I.n, Relation.ReflTransGen I.Adj u I.t →
        ∃ x : List (Fin F.alpha),
          F.toFDFA.leading.mtr
            (if u = I.t then ⟨I.n, by omega⟩ else ⟨u.val, by have := u.isLt; omega⟩) x =
            ⟨I.n, by omega⟩ := by
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], by simp only [↓reduceIte]; exact FLTS.mtr_nil_eq⟩
      | @head a b hab _ ih =>
        by_cases hat : a = I.t
        · exact ⟨[], by simp only [hat, ↓reduceIte]; exact FLTS.mtr_nil_eq⟩
        · obtain ⟨x, hx⟩ := ih
          refine ⟨b :: x, ?_⟩
          simp only [hat, ↓reduceIte]
          change F.toFDFA.leading.mtr (F.trQ ⟨a.val, by have := a.isLt; omega⟩ b) x =
            ⟨I.n, by omega⟩
          have htr : F.trQ ⟨a.val, by have := a.isLt; omega⟩ b =
              if b = I.t then ⟨I.n, by omega⟩ else ⟨b.val, by have := b.isLt; omega⟩ := by
            have hadj : I.adj a b = true := hab
            simp only [F, stconToFinFDFA, a.isLt, ↓reduceDIte, hadj, ↓reduceIte]
          rw [htr]
          exact hx
    obtain ⟨x, hx⟩ := hex I.s hpath
    refine ⟨⟨I.n, by omega⟩, x, [⟨0, I.n_pos⟩], by simp, hx, ?_, ?_⟩
    · exact stconToFinFDFA_mtr_acc I [⟨0, I.n_pos⟩]
    · change decide (I.n = I.n) = true; simp

/-! ### Logspace writer for `stconToFinFDFA` -/

private theorem flatMap_const_eq_replicate' {α : Type*} (N : ℕ) (a : List α) :
    (List.range N).flatMap (fun _ => a) = (List.replicate N ()).flatMap (fun _ => a) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, List.replicate_succ',
      List.flatMap_append, List.flatMap_singleton]

private theorem flatMap_range_true_framed (N : ℕ) :
    (List.range N).flatMap (fun _ => [true, true]) =
      (List.replicate N true).flatMap (fun c => [true, c]) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, List.replicate_succ',
      List.flatMap_append, List.flatMap_singleton]

private theorem flatMap_range_false (N : ℕ) :
    (List.range N).flatMap (fun _ => [false]) = List.replicate N false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, List.replicate_succ']

private theorem frame_eq_flatMap_append (l : List Bool) :
    frame l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l _ => simp [frame]

private theorem finRange_flatMap_range {α : Type*} (m : ℕ) (f : Fin m → List α) :
    (List.finRange m).flatMap f =
      (List.range m).flatMap fun i => if h : i < m then f ⟨i, h⟩ else [] := by
  have hr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hr, List.flatMap_map]
  exact List.flatMap_congr fun i _ => by simp [i.isLt]

private theorem ofFn_flatMap_range {α : Type*} (m : ℕ) (g : Fin m → Bool) (h : Bool → List α) :
    (List.ofFn g).flatMap h =
      (List.range m).flatMap fun i => if hi : i < m then h (g ⟨i, hi⟩) else [] := by
  rw [List.ofFn_eq_map, List.flatMap_map]
  exact finRange_flatMap_range m (fun x => h (g x))

private def emitFramedOnesCode (b u : ℕ) (bound : Expr) (next : ℕ) : List Instr :=
  forCode b u bound (b + 3) next ++ [emit true (b + 4), emit true (b + 2)]

private theorem reachesOut_emitFramedOnesCode {P : CounterProgram} {w : List Bool}
    {B b u next N : ℕ} {bound : Expr} (hcode : P.CodeAt b (emitFramedOnesCode b u bound next))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (next, regs')
        ((List.replicate N true).flatMap fun c => [true, c]) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 5) := hcode i (by simpa [emitFramedOnesCode, forCode] using h)
  have hfor : P.CodeAt b (forCode b u bound (b + 3) next) := by
    rw [emitFramedOnesCode, codeAt_append] at hcode; exact hcode.1
  obtain ⟨regs', hr, hl, hp, hB⟩ := reachesOut_forCode_pres (w := w) hfor hNB regs₀ hu hB₀ hbound
    (fun _ => [true, true]) (fun _ _ rg hl hp hku hB =>
      ⟨rg, ReachesOut.emit (hi 3 (by omega)) hB (ReachesOut.emit (hi 4 (by omega)) hB (.refl _)),
        hl, hp, hku, hB⟩)
  exact ⟨regs', hr.of_eq (flatMap_range_true_framed N), hl, hp, hB⟩

private def emitRawZerosCode (b u : ℕ) (bound : Expr) (next : ℕ) : List Instr :=
  forCode b u bound (b + 3) next ++ [emit false (b + 2)]

private theorem reachesOut_emitRawZerosCode {P : CounterProgram} {w : List Bool}
    {B b u next N : ℕ} {bound : Expr} (hcode : P.CodeAt b (emitRawZerosCode b u bound next))
    (hNB : N ≤ B) (regs₀ : List ℕ) (hu : u < regs₀.length) (hB₀ : ∀ r ∈ regs₀, r ≤ B)
    (hbound : ∀ regs, regs.length = regs₀.length →
      (∀ i < u, regs.getD i 0 = regs₀.getD i 0) → bound.eval regs = N) :
    ∃ regs', P.ReachesOut w (P.Active B) (b, regs₀) (next, regs') (List.replicate N false) ∧
      regs'.length = regs₀.length ∧ (∀ i < u, regs'.getD i 0 = regs₀.getD i 0) ∧
      ∀ r ∈ regs', r ≤ B := by
  have hi (i : ℕ) (h : i < 4) := hcode i (by simpa [emitRawZerosCode, forCode] using h)
  have hfor : P.CodeAt b (forCode b u bound (b + 3) next) := by
    rw [emitRawZerosCode, codeAt_append] at hcode; exact hcode.1
  obtain ⟨regs', hr, hl, hp, hB⟩ := reachesOut_forCode_pres (w := w) hfor hNB regs₀ hu hB₀ hbound
    (fun _ => [false]) (fun _ _ rg hl hp hku hB =>
      ⟨rg, ReachesOut.emit (hi 3 (by omega)) hB (.refl _), hl, hp, hku, hB⟩)
  exact ⟨regs', hr.of_eq (flatMap_range_false N), hl, hp, hB⟩

private def exprSTMat : Expr :=
  add (add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)) (add (mul (reg 3) (reg 0)) (reg 4))

/-- Deterministic logspace counter program computing `stconToFinFDFA` (registers `0..5`:
`N, S, T, q, a, q'`). -/
private def stconToFDFAWriter : CounterProgram where
  code := List.flatten [
    -- 0..5: read STCON header (N, S, T)
    STCONInstance.headerCode 0,
    -- 6..12: framed 1^N 0
    emitFramedUnaryCode 6 3 (reg 0),
    -- 13..19: framed 1^{N+2} 0
    emitFramedUnaryCode 13 3 (add (reg 0) (const 2)),
    -- 20..23: framed 1^1 0
    [emit true 21, emit true 22, emit true 23, emit false 24],
    -- 24..36: framed initQ
    forCode 24 3 (add (reg 0) (const 2)) 27 37,
    [lt (reg 1) (reg 2) 31 28,
     lt (reg 2) (reg 1) 31 29,
     lt (reg 3) (reg 0) 35 30,
     lt (reg 0) (reg 3) 35 33,
     lt (reg 3) (reg 1) 35 32,
     lt (reg 1) (reg 3) 35 33,
     emit true 34, emit true 26,
     emit true 36, emit false 26],
    -- 37..61: framed trQ
    forCode 37 3 (add (reg 0) (const 2)) 40 62,
    forCode 40 4 (reg 0) 43 39,
    forCode 43 5 (add (reg 0) (const 2)) 46 42,
    [lt (reg 3) (reg 0) 47 56,
     read exprSTMat 48 54 54,
     lt (reg 4) (reg 2) 52 49,
     lt (reg 2) (reg 4) 52 50,
     lt (reg 5) (reg 0) 60 51,
     lt (reg 0) (reg 5) 60 58,
     lt (reg 5) (reg 4) 60 53,
     lt (reg 4) (reg 5) 60 58,
     lt (reg 5) (add (reg 0) (const 1)) 60 55,
     lt (add (reg 0) (const 1)) (reg 5) 60 58,
     lt (reg 5) (reg 3) 60 57,
     lt (reg 3) (reg 5) 60 58,
     emit true 59, emit true 45,
     emit true 61, emit false 45],
    -- 62..66: framed initP (N + 2 ones)
    emitFramedOnesCode 62 3 (add (reg 0) (const 2)) 67,
    -- 67..71: framed trP ((N + 2) * N ones)
    emitFramedOnesCode 67 3 (mul (add (reg 0) (const 2)) (reg 0)) 72,
    -- 72: close frame
    [emit false 73],
    -- 73..78: accP = 0^N 1 0
    emitRawZerosCode 73 3 (reg 0) 77,
    [emit true 78, emit false 79],
    -- 79: halt
    [halt []]]
  registers := 6

private theorem reachesOut_eq_branch {P : CounterProgram} {w : List Bool} {B pc pcT pcF : ℕ}
    {e1 e2 : Expr} {regs : List ℕ} {v1 v2 : ℕ}
    (h0 : P.instr pc = lt e1 e2 pcF (pc + 1))
    (h1 : P.instr (pc + 1) = lt e2 e1 pcF pcT)
    (hB : ∀ r ∈ regs, r ≤ B) (he1 : e1.eval regs = v1) (he2 : e2.eval regs = v2) :
    P.ReachesOut w (P.Active B) (pc, regs) (if v1 = v2 then pcT else pcF, regs) [] := by
  by_cases heq : v1 = v2
  · simp only [heq, ↓reduceIte]
    refine ReachesOut.lt h0 hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    refine ReachesOut.lt h1 hB ?_
    simp only [he1, he2, heq, lt_irrefl, ↓reduceIte]
    exact .refl _
  · simp only [heq, ↓reduceIte]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · refine ReachesOut.lt h0 hB ?_
      simp only [he1, he2, hlt, ↓reduceIte]
      exact .refl _
    · refine ReachesOut.lt h0 hB ?_
      simp only [he1, he2, Nat.not_lt.mpr (le_of_lt hgt), ↓reduceIte]
      refine ReachesOut.lt h1 hB ?_
      simp only [he1, he2, hgt, ↓reduceIte]
      exact .refl _

private theorem encode_stconToFinFDFA_decomp (I : STCONInstance) :
    (stconToFinFDFA I).encode =
      ((List.replicate I.n true ++ [false]).flatMap fun c => [true, c]) ++
      ((List.replicate (I.n + 2) true ++ [false]).flatMap fun c => [true, c]) ++
      [true, true, true, false] ++
      ((List.range (I.n + 2)).flatMap fun q' =>
        [true, decide (q' = if I.s = I.t then I.n else I.s.val)]) ++
      ((List.range (I.n + 2)).flatMap fun q => (List.range I.n).flatMap fun a =>
        (List.range (I.n + 2)).flatMap fun q' =>
          if h : q < I.n + 2 ∧ a < I.n ∧ q' < I.n + 2 then
            [true, decide ((stconToFinFDFA I).trQ ⟨q, h.1⟩ ⟨a, h.2.1⟩ = ⟨q', h.2.2⟩)]
          else []) ++
      ((List.replicate (I.n + 2) true).flatMap fun c => [true, c]) ++
      ((List.replicate ((I.n + 2) * I.n) true).flatMap fun c => [true, c]) ++
      [false] ++
      List.replicate I.n false ++ [true, false] := by
  set F := stconToFinFDFA I
  have hinitQ : F.initQBits.flatMap (fun c => [true, c]) =
      (List.range (I.n + 2)).flatMap fun q' =>
        [true, decide (q' = if I.s = I.t then I.n else I.s.val)] := by
    rw [F.initQBits_flatMap]
    dsimp only [F, stconToFinFDFA]
    rw [ofFn_flatMap_range]
    refine List.flatMap_congr fun q' hq' => ?_
    rw [List.mem_range] at hq'
    simp only [hq', ↓reduceDIte]
    split_ifs
    · congr 2; exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; exact eq_comm)
    · congr 2; exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; exact eq_comm)
  have htrQ : F.trQBits.flatMap (fun c => [true, c]) =
      (List.range (I.n + 2)).flatMap fun q => (List.range I.n).flatMap fun a =>
        (List.range (I.n + 2)).flatMap fun q' =>
          if h : q < I.n + 2 ∧ a < I.n ∧ q' < I.n + 2 then
            [true, decide ((stconToFinFDFA I).trQ ⟨q, h.1⟩ ⟨a, h.2.1⟩ = ⟨q', h.2.2⟩)] else [] := by
    rw [F.trQBits_flatMap, finRange_flatMap_range]
    refine List.flatMap_congr fun q hq => ?_
    rw [List.mem_range] at hq
    simp only [hq, ↓reduceDIte]
    rw [finRange_flatMap_range]
    refine List.flatMap_congr fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [ha, ↓reduceDIte]
    rw [ofFn_flatMap_range]
    refine List.flatMap_congr fun q' hq' => ?_
    rw [List.mem_range] at hq'
    have hq1 : q < I.n + 2 := hq
    have ha1 : a < I.n := ha
    have hq'1 : q' < I.n + 2 := hq'
    simp only [hq', hq1, ha1, hq'1, and_self, ↓reduceDIte]
    rfl
  have hinitP : F.initPBits = List.replicate (I.n + 2) true := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < I.n + 2
    · have h := F.getElem?_initPBits (q := i) (p := 0) hi F.hk
      simpa [F, stconToFinFDFA, hi] using h
    · rw [List.getElem?_eq_none (by rw [F.length_initPBits]; simp [F, stconToFinFDFA]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have htrP : F.trPBits = List.replicate ((I.n + 2) * I.n) true := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < (I.n + 2) * I.n
    · have hq : i / I.n < I.n + 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have ha : i % I.n < I.n := Nat.mod_lt _ F.halpha
      have h := F.getElem?_trPBits (q := i / I.n) (p := 0) (a := i % I.n) (p' := 0)
        hq F.hk ha F.hk
      have hidx : i / I.n * I.n + i % I.n = i := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i I.n
      simpa [F, stconToFinFDFA, hidx, hi] using h
    · rw [List.getElem?_eq_none (by rw [F.length_trPBits]; simp [F, stconToFinFDFA]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have haccP : F.accPBits = List.replicate I.n false ++ [true, false] := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < I.n + 2
    · have h : F.accPBits[i]? = some (decide (i = I.n)) := by
        simpa [F, stconToFinFDFA] using F.getElem?_accPBits (q := i) (p := 0) hi F.hk
      rw [h]
      by_cases hlt : i < I.n
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        have hne : i ≠ I.n := by omega
        simp [hlt, hne]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        by_cases heq : i = I.n
        · subst heq; simp
        · have hi1 : i - I.n = 1 := by omega
          rw [hi1]; simp [heq]
    · rw [List.getElem?_eq_none (by rw [F.length_accPBits]; simp [F, stconToFinFDFA]; omega),
        List.getElem?_eq_none (by simp; omega)]
  rw [F.encode_eq_parts, hinitQ, htrQ, hinitP, htrP, haccP]
  simp [F, stconToFinFDFA, List.append_assoc]

private theorem computableInLogSpace_stconToFinFDFA :
    ComputableInLogSpace stconToFinFDFA encSTCON encFinFDFA := by
  refine stconToFDFAWriter.computableInLogSpace_of_reachesOut 2 fun I => ?_
  set w := encSTCON I
  set B := (w.length + 1) ^ 2
  have hwlen : w.length = I.n + I.s + I.t + 3 + I.n * I.n := I.length_encode
  have hnB : I.n + 2 ≤ B := by
    have : w.length + 1 ≤ (w.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hprodB : (I.n + 2) * I.n ≤ B := by
    have h1 : I.n + 2 ≤ w.length + 1 := by omega
    have h2 : I.n ≤ w.length + 1 := by omega
    have := Nat.mul_le_mul h1 h2
    simpa only [B, pow_two] using this
  have hhdr : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
      stconToFDFAWriter.init (6, [I.n, I.s.val, I.t.val, 0, 0, 0]) [] := by
    have hc0 : stconToFDFAWriter.CodeAt 0 (STCONInstance.headerCode 0) :=
      codeAt_of_prefix ⟨_, rfl⟩
    exact I.reachesOut_headerCode hc0 (by omega) (by simp)
  let r0 : List ℕ := [I.n, I.s.val, I.t.val, 0, 0, 0]
  have hr0 : r0.length = 6 := rfl
  have hB0 : ∀ r ∈ r0, r ≤ B := by
    have hs := I.s.isLt; have ht := I.t.isLt
    intro r hr
    simp only [r0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hc6 : stconToFDFAWriter.CodeAt 6 (emitFramedUnaryCode 6 3 (reg 0)) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r1, hr1, hl1, hp1, hB1⟩ := reachesOut_emitFramedUnaryCode (w := w) (N := I.n) hc6
    (by omega) r0 (by omega) hB0 (fun rg _ hp => hp 0 (by omega))
  have hc13 : stconToFDFAWriter.CodeAt 13 (emitFramedUnaryCode 13 3 (add (reg 0) (const 2))) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r2, hr2, hl2, hp2, hB2⟩ := reachesOut_emitFramedUnaryCode (w := w) (N := I.n + 2) hc13
    hnB r1 (by omega) hB1 (fun rg _ hp => by
      simp only [eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans (hp1 0 (by omega))]; rfl)
  have h20 : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
      (20, r2) (24, r2) [true, true, true, false] :=
    ReachesOut.emit rfl hB2 (ReachesOut.emit rfl hB2
      (ReachesOut.emit rfl hB2 (ReachesOut.emit rfl hB2 (.refl _))))
  have hc24 : stconToFDFAWriter.CodeAt 24 (forCode 24 3 (add (reg 0) (const 2)) 27 37) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have h2_0 : r2.getD 0 0 = I.n := (hp2 0 (by omega)).trans (hp1 0 (by omega))
  have h2_1 : r2.getD 1 0 = I.s.val := (hp2 1 (by omega)).trans (hp1 1 (by omega))
  have h2_2 : r2.getD 2 0 = I.t.val := (hp2 2 (by omega)).trans (hp1 2 (by omega))
  obtain ⟨r3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := w) hc24 hnB r2 (by omega) hB2
    (fun rg _ hp => by simp only [eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans h2_0])
    (fun q' => [true, decide (q' = if I.s = I.t then I.n else I.s.val)])
    (fun q' _ rg hl hp hq'r hB => by
      have hN : rg.getD 0 0 = I.n := (hp 0 (by omega)).trans h2_0
      have hS : rg.getD 1 0 = I.s.val := (hp 1 (by omega)).trans h2_1
      have hT : rg.getD 2 0 = I.t.val := (hp 2 (by omega)).trans h2_2
      refine ⟨rg, ?_, hl, hp, hq'r, hB⟩
      have hbr0 := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
        (pc := 27) (pcT := 29) (pcF := 31) rfl rfl hB hS hT
      have hT_emit : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
          (33, rg) (26, rg) [true, true] :=
        ReachesOut.emit rfl hB (ReachesOut.emit rfl hB (.refl _))
      have hF_emit : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
          (35, rg) (26, rg) [true, false] :=
        ReachesOut.emit rfl hB (ReachesOut.emit rfl hB (.refl _))
      by_cases hst : I.s = I.t
      · have hst' : I.s.val = I.t.val := congrArg Fin.val hst
        simp only [hst', ↓reduceIte] at hbr0
        simp only [hst, ↓reduceIte]
        have hbr1 := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
          (pc := 29) (pcT := 33) (pcF := 35) rfl rfl hB hq'r hN
        by_cases hqN : q' = I.n
        · simp only [hqN, ↓reduceIte] at hbr1; simp only [hqN, decide_true]
          exact (hbr0.trans (hbr1.trans hT_emit)).of_eq rfl
        · simp only [hqN, ↓reduceIte] at hbr1; simp only [hqN, decide_false]
          exact (hbr0.trans (hbr1.trans hF_emit)).of_eq rfl
      · have hst' : I.s.val ≠ I.t.val := fun h => hst (Fin.ext h)
        simp only [hst', ↓reduceIte] at hbr0
        simp only [hst, ↓reduceIte]
        have hbr1 := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
          (pc := 31) (pcT := 33) (pcF := 35) rfl rfl hB hq'r hS
        by_cases hqS : q' = I.s.val
        · simp only [hqS, ↓reduceIte] at hbr1; simp only [hqS, decide_true]
          exact (hbr0.trans (hbr1.trans hT_emit)).of_eq rfl
        · simp only [hqS, ↓reduceIte] at hbr1; simp only [hqS, decide_false]
          exact (hbr0.trans (hbr1.trans hF_emit)).of_eq rfl)
  have h3_0 : r3.getD 0 0 = I.n := (hp3 0 (by omega)).trans h2_0
  have h3_1 : r3.getD 1 0 = I.s.val := (hp3 1 (by omega)).trans h2_1
  have h3_2 : r3.getD 2 0 = I.t.val := (hp3 2 (by omega)).trans h2_2
  have hc37 : stconToFDFAWriter.CodeAt 37 (forCode 37 3 (add (reg 0) (const 2)) 40 62) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc40 : stconToFDFAWriter.CodeAt 40 (forCode 40 4 (reg 0) 43 39) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hc43 : stconToFDFAWriter.CodeAt 43 (forCode 43 5 (add (reg 0) (const 2)) 46 42) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := w) hc37 hnB r3 (by omega) hB3
    (fun rg _ hp => by simp only [eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans h3_0])
    (fun q => (List.range I.n).flatMap fun a => (List.range (I.n + 2)).flatMap fun q' =>
      if h : q < I.n + 2 ∧ a < I.n ∧ q' < I.n + 2 then
        [true, decide ((stconToFinFDFA I).trQ ⟨q, h.1⟩ ⟨a, h.2.1⟩ = ⟨q', h.2.2⟩)] else [])
    (fun q hq rg1 hl1 hp1 hqr hB1 => by
      have hN1 : rg1.getD 0 0 = I.n := (hp1 0 (by omega)).trans h3_0
      have hS1 : rg1.getD 1 0 = I.s.val := (hp1 1 (by omega)).trans h3_1
      have hT1 : rg1.getD 2 0 = I.t.val := (hp1 2 (by omega)).trans h3_2
      obtain ⟨rg2, hr2', hl2', hp2', hB2'⟩ := reachesOut_forCode_pres (w := w) hc40 (by omega)
        rg1 (by omega) hB1 (fun rg _ hp => (hp 0 (by omega)).trans hN1)
        (fun a => (List.range (I.n + 2)).flatMap fun q' =>
          if h : q < I.n + 2 ∧ a < I.n ∧ q' < I.n + 2 then
            [true, decide ((stconToFinFDFA I).trQ ⟨q, h.1⟩ ⟨a, h.2.1⟩ = ⟨q', h.2.2⟩)] else [])
        (fun a ha rg2 hl2' hp2' har hB2' => by
          have hN2 : rg2.getD 0 0 = I.n := (hp2' 0 (by omega)).trans hN1
          have hS2 : rg2.getD 1 0 = I.s.val := (hp2' 1 (by omega)).trans hS1
          have hT2 : rg2.getD 2 0 = I.t.val := (hp2' 2 (by omega)).trans hT1
          have hq2 : rg2.getD 3 0 = q := (hp2' 3 (by omega)).trans hqr
          obtain ⟨rg3, hr3', hl3', hp3', hB3'⟩ := reachesOut_forCode_pres (w := w) hc43 hnB
            rg2 (by omega) hB2'
            (fun rg _ hp => by
              simp only [eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans hN2])
            (fun q' => if h : q < I.n + 2 ∧ a < I.n ∧ q' < I.n + 2 then
              [true, decide ((stconToFinFDFA I).trQ ⟨q, h.1⟩ ⟨a, h.2.1⟩ = ⟨q', h.2.2⟩)] else [])
            (fun q' hq' rg3 hl3' hp3' hq'r hB3' => by
              have hN3 : rg3.getD 0 0 = I.n := (hp3' 0 (by omega)).trans hN2
              have hS3 : rg3.getD 1 0 = I.s.val := (hp3' 1 (by omega)).trans hS2
              have hT3 : rg3.getD 2 0 = I.t.val := (hp3' 2 (by omega)).trans hT2
              have hq3 : rg3.getD 3 0 = q := (hp3' 3 (by omega)).trans hq2
              have ha3 : rg3.getD 4 0 = a := (hp3' 4 (by omega)).trans har
              refine ⟨rg3, ?_, hl3', hp3', hq'r, hB3'⟩
              simp only [hq, ha, hq', and_self, ↓reduceDIte]
              have hT_emit : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
                  (58, rg3) (45, rg3) [true, true] :=
                ReachesOut.emit rfl hB3' (ReachesOut.emit rfl hB3' (.refl _))
              have hF_emit : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
                  (60, rg3) (45, rg3) [true, false] :=
                ReachesOut.emit rfl hB3' (ReachesOut.emit rfl hB3' (.refl _))
              refine ReachesOut.lt rfl hB3' ?_
              simp only [eval_reg, hq3, hN3]
              by_cases hqN : q < I.n
              · simp only [hqN, ↓reduceIte]
                refine ReachesOut.read rfl hB3' ?_
                have hmat : w[exprSTMat.eval rg3]? = some (I.adj ⟨q, hqN⟩ ⟨a, ha⟩) := by
                  simp only [w, encSTCON_apply, exprSTMat, eval_add, eval_mul, eval_const,
                    eval_reg, hN3, hS3, hT3, hq3, ha3]
                  exact I.getElem?_encode_matrix hqN ha
                rw [hmat]
                cases hadj : I.adj ⟨q, hqN⟩ ⟨a, ha⟩ with
                | true =>
                  have hbr_at := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
                    (pc := 48) (pcT := 50) (pcF := 52) rfl rfl hB3' ha3 hT3
                  by_cases hat : (⟨a, ha⟩ : Fin I.n) = I.t
                  · have hat' : a = I.t.val := congrArg Fin.val hat
                    simp only [hat', ↓reduceIte] at hbr_at
                    have hbr := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
                      (pc := 50) (pcT := 58) (pcF := 60) rfl rfl hB3' hq'r hN3
                    have hval : decide ((stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩) =
                        decide (q' = I.n) := by
                      have htr : (stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ =
                          ⟨I.n, by simp [stconToFinFDFA]⟩ := by
                        simp only [stconToFinFDFA, hqN, ↓reduceDIte, hadj, ↓reduceIte]
                        simp [hat]
                      rw [htr]
                      exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; exact eq_comm)
                    rw [hval]
                    by_cases hq'N : q' = I.n
                    · simp only [hq'N, ↓reduceIte] at hbr; simp only [hq'N, decide_true]
                      exact (hbr_at.trans (hbr.trans hT_emit)).of_eq rfl
                    · simp only [hq'N, ↓reduceIte] at hbr; simp only [hq'N, decide_false]
                      exact (hbr_at.trans (hbr.trans hF_emit)).of_eq rfl
                  · have hat' : a ≠ I.t.val := fun h => hat (Fin.ext h)
                    simp only [hat', ↓reduceIte] at hbr_at
                    have hbr := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
                      (pc := 52) (pcT := 58) (pcF := 60) rfl rfl hB3' hq'r ha3
                    have hval : decide ((stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩) =
                        decide (q' = a) := by
                      have htr : (stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ =
                          ⟨a, by simp [stconToFinFDFA]; omega⟩ := by
                        simp only [stconToFinFDFA, hqN, ↓reduceDIte, hadj, ↓reduceIte]
                        simp [hat]
                      rw [htr]
                      exact decide_eq_decide.mpr (by rw [Fin.ext_iff]; exact eq_comm)
                    rw [hval]
                    by_cases hq'a : q' = a
                    · simp only [hq'a, ↓reduceIte] at hbr; simp only [hq'a, decide_true]
                      exact (hbr_at.trans (hbr.trans hT_emit)).of_eq rfl
                    · simp only [hq'a, ↓reduceIte] at hbr; simp only [hq'a, decide_false]
                      exact (hbr_at.trans (hbr.trans hF_emit)).of_eq rfl
                | false =>
                  have hN1_eval : (add (reg 0) (const 1)).eval rg3 = I.n + 1 := by
                    simp only [eval_add, eval_reg, eval_const, hN3]
                  have hbr := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
                    (pc := 54) (pcT := 58) (pcF := 60) rfl rfl hB3' hq'r hN1_eval
                  have hval : decide ((stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩) =
                      decide (q' = I.n + 1) := by
                    refine decide_eq_decide.mpr ?_
                    simp only [stconToFinFDFA, hqN, ↓reduceDIte, hadj, Fin.ext_iff]
                    exact eq_comm
                  rw [hval]
                  by_cases hq'd : q' = I.n + 1
                  · simp only [hq'd, ↓reduceIte] at hbr; simp only [hq'd, decide_true]
                    exact (hbr.trans hT_emit).of_eq rfl
                  · simp only [hq'd, ↓reduceIte] at hbr; simp only [hq'd, decide_false]
                    exact (hbr.trans hF_emit).of_eq rfl
              · simp only [hqN, ↓reduceIte]
                have hbr := reachesOut_eq_branch (P := stconToFDFAWriter) (w := w) (B := B)
                  (pc := 56) (pcT := 58) (pcF := 60) rfl rfl hB3' hq'r hq3
                have hval : decide ((stconToFinFDFA I).trQ ⟨q, hq⟩ ⟨a, ha⟩ = ⟨q', hq'⟩) =
                    decide (q' = q) := by
                  refine decide_eq_decide.mpr ?_
                  simp only [stconToFinFDFA, hqN, ↓reduceDIte, Fin.ext_iff]
                  exact eq_comm
                rw [hval]
                by_cases hq'q : q' = q
                · simp only [hq'q, ↓reduceIte] at hbr; simp only [hq'q, decide_true]
                  exact (hbr.trans hT_emit).of_eq rfl
                · simp only [hq'q, ↓reduceIte] at hbr; simp only [hq'q, decide_false]
                  exact (hbr.trans hF_emit).of_eq rfl)
          exact ⟨rg3, hr3', hl3'.trans hl2', fun i hi => (hp3' i (by omega)).trans (hp2' i hi),
            (hp3' 4 (by omega)).trans har, hB3'⟩)
      exact ⟨rg2, hr2', hl2'.trans hl1, fun i hi => (hp2' i (by omega)).trans (hp1 i hi),
        (hp2' 3 (by omega)).trans hqr, hB2'⟩)
  have h4_0 : r4.getD 0 0 = I.n := (hp4 0 (by omega)).trans h3_0
  have hc62 : stconToFDFAWriter.CodeAt 62 (emitFramedOnesCode 62 3 (add (reg 0) (const 2)) 67) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r5, hr5, hl5, hp5, hB5⟩ := reachesOut_emitFramedOnesCode (w := w) (N := I.n + 2) hc62
    hnB r4 (by omega) hB4 (fun rg _ hp => by
      simp only [eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans h4_0])
  have h5_0 : r5.getD 0 0 = I.n := (hp5 0 (by omega)).trans h4_0
  have hc67 : stconToFDFAWriter.CodeAt 67
      (emitFramedOnesCode 67 3 (mul (add (reg 0) (const 2)) (reg 0)) 72) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r6, hr6, hl6, hp6, hB6⟩ := reachesOut_emitFramedOnesCode (w := w) (N := (I.n + 2) * I.n)
    hc67 hprodB r5 (by omega) hB5 (fun rg _ hp => by
      simp only [eval_mul, eval_add, eval_reg, eval_const, (hp 0 (by omega)).trans h5_0])
  have h6_0 : r6.getD 0 0 = I.n := (hp6 0 (by omega)).trans h5_0
  have h72 : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
      (72, r6) (73, r6) [false] :=
    ReachesOut.emit rfl hB6 (.refl _)
  have hc73 : stconToFDFAWriter.CodeAt 73 (emitRawZerosCode 73 3 (reg 0) 77) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r7, hr7, hl7, hp7, hB7⟩ := reachesOut_emitRawZerosCode (w := w) (N := I.n) hc73
    (by omega) r6 (by omega) hB6 (fun rg _ hp => (hp 0 (by omega)).trans h6_0)
  have h77 : stconToFDFAWriter.ReachesOut w (stconToFDFAWriter.Active B)
      (77, r7) (79, r7) [true, false] :=
    ReachesOut.emit rfl hB7 (ReachesOut.emit rfl hB7 (.refl _))
  have hchain := hhdr.trans (hr1.trans (hr2.trans (h20.trans (hr3.trans
    (hr4.trans (hr5.trans (hr6.trans (h72.trans (hr7.trans h77)))))))))
  refine ⟨(79, r7), _, [], hchain, rfl, ?_, hB7⟩
  rw [encFinFDFA_apply, encode_stconToFinFDFA_decomp]
  simp only [List.nil_append, List.append_nil, List.append_assoc]

/-! ### Saturated empty FDFA of alphabet `I.n` (for Proposition 2 hardness) -/

private def emptyFinFDFAOfSTCON (I : STCONInstance) : FinFDFA where
  alpha := I.n
  n := 1
  k := 1
  halpha := I.n_pos
  hn := by decide
  hk := by decide
  initQ := ⟨0, by decide⟩
  trQ _ _ := ⟨0, by decide⟩
  initP _ := ⟨0, by decide⟩
  trP _ _ _ := ⟨0, by decide⟩
  accP _ _ := false

private theorem language_emptyFinFDFAOfSTCON (I : STCONInstance) :
    (emptyFinFDFAOfSTCON I).toFDFA.language = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [FDFA.mem_language, FDFA.accepts_iff]
  change ¬ (false = true)
  decide

private theorem isSaturated_emptyFinFDFAOfSTCON (I : STCONInstance) :
    (emptyFinFDFAOfSTCON I).toFDFA.IsSaturated := by
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ _
  simp [language_emptyFinFDFAOfSTCON]

private def emptyFDFAWriter : CounterProgram where
  code := List.flatten [
    -- 0..5: read STCON header (N, S, T)
    STCONInstance.headerCode 0,
    -- 6..12: framed 1^N 0
    emitFramedUnaryCode 6 3 (reg 0),
    -- 13..22: framed 1^1 0, 1^1 0, initQ=[true]
    [emit true 14, emit true 15, emit true 16, emit false 17,
     emit true 18, emit true 19, emit true 20, emit false 21,
     emit true 22, emit true 23],
    -- 23..27: framed trQ (N ones)
    emitFramedOnesCode 23 3 (reg 0) 28,
    -- 28..29: framed initP=[true]
    [emit true 29, emit true 30],
    -- 30..34: framed trP (N ones)
    emitFramedOnesCode 30 3 (reg 0) 35,
    -- 35..36: close frame + accP=[false]
    [emit false 36, emit false 37],
    -- 37: halt
    [halt []]]
  registers := 4

private theorem encode_emptyFinFDFAOfSTCON_decomp (I : STCONInstance) :
    (emptyFinFDFAOfSTCON I).encode =
      ((List.replicate I.n true ++ [false]).flatMap fun c => [true, c]) ++
      [true, true, true, false, true, true, true, false, true, true] ++
      ((List.replicate I.n true).flatMap fun c => [true, c]) ++
      [true, true] ++
      ((List.replicate I.n true).flatMap fun c => [true, c]) ++
      [false, false] := by
  set F := emptyFinFDFAOfSTCON I
  have htrQ : F.trQBits = List.replicate I.n true := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < I.n
    · have h := F.getElem?_trQBits (q := 0) (a := i) (q' := 0) F.hn hi F.hn
      simpa [F, emptyFinFDFAOfSTCON, hi] using h
    · rw [List.getElem?_eq_none (by rw [F.length_trQBits]; simp [F, emptyFinFDFAOfSTCON]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have htrP : F.trPBits = List.replicate I.n true := by
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < I.n
    · have h := F.getElem?_trPBits (q := 0) (p := 0) (a := i) (p' := 0)
        F.hn F.hk hi F.hk
      simpa [F, emptyFinFDFAOfSTCON, hi] using h
    · rw [List.getElem?_eq_none (by rw [F.length_trPBits]; simp [F, emptyFinFDFAOfSTCON]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have hinitQ : F.initQBits = [true] := by
    refine List.ext_getElem? fun i => ?_
    cases i with
    | zero =>
      have h := F.getElem?_initQBits (j := 0) F.hn
      simpa [F, emptyFinFDFAOfSTCON] using h
    | succ i =>
      rw [List.getElem?_eq_none (by rw [F.length_initQBits]; simp [F, emptyFinFDFAOfSTCON]),
        List.getElem?_eq_none (by simp)]
  have hinitP : F.initPBits = [true] := by
    refine List.ext_getElem? fun i => ?_
    cases i with
    | zero =>
      have h := F.getElem?_initPBits (q := 0) (p := 0) F.hn F.hk
      simpa [F, emptyFinFDFAOfSTCON] using h
    | succ i =>
      rw [List.getElem?_eq_none (by rw [F.length_initPBits]; simp [F, emptyFinFDFAOfSTCON]),
        List.getElem?_eq_none (by simp)]
  have haccP : F.accPBits = [false] := by
    refine List.ext_getElem? fun i => ?_
    cases i with
    | zero =>
      have h := F.getElem?_accPBits (q := 0) (p := 0) F.hn F.hk
      simpa [F, emptyFinFDFAOfSTCON] using h
    | succ i =>
      rw [List.getElem?_eq_none (by rw [F.length_accPBits]; simp [F, emptyFinFDFAOfSTCON]),
        List.getElem?_eq_none (by simp)]
  rw [F.encode_eq_parts, hinitQ, htrQ, hinitP, htrP, haccP]
  simp [F, emptyFinFDFAOfSTCON, List.append_assoc]

private theorem computableInLogSpace_emptyFinFDFAOfSTCON :
    ComputableInLogSpace emptyFinFDFAOfSTCON encSTCON encFinFDFA := by
  refine emptyFDFAWriter.computableInLogSpace_of_reachesOut 1 fun I => ?_
  set w := encSTCON I
  set B := (w.length + 1) ^ 1
  have hwlen : w.length = I.n + I.s + I.t + 3 + I.n * I.n := I.length_encode
  have hnB : I.n ≤ B := by simp only [B, pow_one]; omega
  have hhdr : emptyFDFAWriter.ReachesOut w (emptyFDFAWriter.Active B)
      emptyFDFAWriter.init (6, [I.n, I.s.val, I.t.val, 0]) [] := by
    have hc0 : emptyFDFAWriter.CodeAt 0 (STCONInstance.headerCode 0) :=
      codeAt_of_prefix ⟨_, rfl⟩
    exact I.reachesOut_headerCode hc0 hnB (by simp)
  let r0 : List ℕ := [I.n, I.s.val, I.t.val, 0]
  have hr0 : r0.length = 4 := rfl
  have hB0 : ∀ r ∈ r0, r ≤ B := by
    have hs := I.s.isLt; have ht := I.t.isLt
    intro r hr
    simp only [r0, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  have hc6 : emptyFDFAWriter.CodeAt 6 (emitFramedUnaryCode 6 3 (reg 0)) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r1, hr1, hl1, hp1, hB1⟩ := reachesOut_emitFramedUnaryCode (w := w) (N := I.n) hc6
    hnB r0 (by omega) hB0 (fun rg _ hp => hp 0 (by omega))
  have h13 : emptyFDFAWriter.ReachesOut w (emptyFDFAWriter.Active B) (13, r1) (23, r1)
      [true, true, true, false, true, true, true, false, true, true] :=
    ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1
      (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1
        (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1 (ReachesOut.emit rfl hB1
          (ReachesOut.emit rfl hB1 (.refl _))))))))))
  have hc23 : emptyFDFAWriter.CodeAt 23 (emitFramedOnesCode 23 3 (reg 0) 28) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have h1_0 : r1.getD 0 0 = I.n := hp1 0 (by omega)
  obtain ⟨r2, hr2, hl2, hp2, hB2⟩ := reachesOut_emitFramedOnesCode (w := w) (N := I.n) hc23
    hnB r1 (by omega) hB1 (fun rg _ hp => (hp 0 (by omega)).trans h1_0)
  have h28 : emptyFDFAWriter.ReachesOut w (emptyFDFAWriter.Active B) (28, r2) (30, r2)
      [true, true] :=
    ReachesOut.emit rfl hB2 (ReachesOut.emit rfl hB2 (.refl _))
  have hc30 : emptyFDFAWriter.CodeAt 30 (emitFramedOnesCode 30 3 (reg 0) 35) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have h2_0 : r2.getD 0 0 = I.n := (hp2 0 (by omega)).trans h1_0
  obtain ⟨r3, hr3, hl3, hp3, hB3⟩ := reachesOut_emitFramedOnesCode (w := w) (N := I.n) hc30
    hnB r2 (by omega) hB2 (fun rg _ hp => (hp 0 (by omega)).trans h2_0)
  have h35 : emptyFDFAWriter.ReachesOut w (emptyFDFAWriter.Active B) (35, r3) (37, r3)
      [false, false] :=
    ReachesOut.emit rfl hB3 (ReachesOut.emit rfl hB3 (.refl _))
  have hchain := hhdr.trans (hr1.trans (h13.trans (hr2.trans (h28.trans (hr3.trans h35)))))
  refine ⟨(37, r3), _, [], hchain, rfl, ?_, hB3⟩
  rw [encFinFDFA_apply, encode_emptyFinFDFAOfSTCON_decomp]
  simp only [List.nil_append, List.append_nil, List.append_assoc]

/-! ### Theorem 3 and Proposition 2: `NL`-completeness -/

/-- **Theorem 3 (non-emptiness, `thm:non-emptiness`, `main.tex:460-471`)**:
FDFA non-emptiness is `NL`-complete under logarithmic-space many-one reductions. -/
public theorem fdfaNonEmptiness_NL_complete :
    LogSpaceComplete Cslib.Complexity.NL encFinFDFA fdfaNonEmptiness :=
  ⟨fdfaNonEmptiness_mem_NL,
    STCON.logSpaceHard.trans
      ⟨stconToFinFDFA, computableInLogSpace_stconToFinFDFA,
        fun I => (stconToFinFDFA_mem_iff I).symm⟩⟩

/-- **Theorem 3 (emptiness, `thm:non-emptiness`, `main.tex:460-471`)**:
FDFA emptiness is `NL`-complete under logarithmic-space many-one reductions. -/
public theorem fdfaEmptiness_NL_complete :
    LogSpaceComplete Cslib.Complexity.NL encFinFDFA fdfaEmptiness := by
  refine ⟨fdfaEmptiness_mem_NL, ?_⟩
  rw [fdfaEmptiness_eq_compl]
  exact STCON.compl_logSpaceComplete.2.trans
    (LogSpaceReducible.compl
      ⟨stconToFinFDFA, computableInLogSpace_stconToFinFDFA,
        fun I => (stconToFinFDFA_mem_iff I).symm⟩)

/-- **Theorem 3 (universality, `thm:non-emptiness`, `main.tex:460-471`)**:
FDFA universality is `NL`-complete under logarithmic-space many-one reductions. -/
public theorem fdfaUniversality_NL_complete :
    LogSpaceComplete Cslib.Complexity.NL encFinFDFA fdfaUniversality :=
  ⟨fdfaUniversality_mem_NL,
    fdfaEmptiness_NL_complete.2.trans
      ⟨FinFDFA.compl, finFDFA_compl_logSpace, fun F => by
        rw [mem_fdfaUniversality_iff, F.compl_compl]⟩⟩

private def stconToSatPair (I : STCONInstance) : SatFinFDFAPair where
  pair := ⟨stconToFinFDFA I, emptyFinFDFAOfSTCON I, rfl⟩
  hsat₁ := isSaturated_stconToFinFDFA I
  hsat₂ := isSaturated_emptyFinFDFAOfSTCON I

private theorem computableInLogSpace_stconToSatPair :
    ComputableInLogSpace stconToSatPair encSTCON encSatFinFDFAPair :=
  (ComputableInLogSpace.pair computableInLogSpace_stconToFinFDFA
    computableInLogSpace_emptyFinFDFAOfSTCON).congr fun I => by
      simp [encSatFinFDFAPair_apply, encFinFDFAPair_apply, encPair_apply, encFinFDFA_apply,
        stconToSatPair]

private theorem stconToSatPair_containment_iff (I : STCONInstance) :
    I ∈ STCONᶜ ↔ stconToSatPair I ∈ saturatedFdfaContainment := by
  have hemp : (stconToSatPair I).pair.sndFDFA.language = ∅ := language_emptyFinFDFAOfSTCON I
  change I ∉ STCON ↔
    (stconToSatPair I).pair.F₁.toFDFA.language ⊆ (stconToSatPair I).pair.sndFDFA.language
  rw [hemp, Set.subset_empty_iff, ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (stconToFinFDFA_mem_iff I).symm

private theorem stconToSatPair_equality_iff (I : STCONInstance) :
    I ∈ STCONᶜ ↔ stconToSatPair I ∈ saturatedFdfaEquality := by
  have hemp : (stconToSatPair I).pair.sndFDFA.language = ∅ := language_emptyFinFDFAOfSTCON I
  change I ∉ STCON ↔
    (stconToSatPair I).pair.F₁.toFDFA.language = (stconToSatPair I).pair.sndFDFA.language
  rw [hemp, ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (stconToFinFDFA_mem_iff I).symm

/-- **Proposition 2 (containment, `prop:containment`, `main.tex:473-478`)**:
Containment for saturated FDFAs is `NL`-complete under logarithmic-space many-one reductions. -/
public theorem saturatedFdfaContainment_NL_complete :
    LogSpaceComplete Cslib.Complexity.NL encSatFinFDFAPair saturatedFdfaContainment :=
  ⟨saturatedFdfaContainment_mem_NL,
    STCON.compl_logSpaceComplete.2.trans
      ⟨stconToSatPair, computableInLogSpace_stconToSatPair, stconToSatPair_containment_iff⟩⟩

/-- **Proposition 2 (equality, `prop:containment`, `main.tex:473-478`)**:
Equality for saturated FDFAs is `NL`-complete under logarithmic-space many-one reductions. -/
public theorem saturatedFdfaEquality_NL_complete :
    LogSpaceComplete Cslib.Complexity.NL encSatFinFDFAPair saturatedFdfaEquality :=
  ⟨saturatedFdfaEquality_mem_NL,
    STCON.compl_logSpaceComplete.2.trans
      ⟨stconToSatPair, computableInLogSpace_stconToSatPair, stconToSatPair_equality_iff⟩⟩

end

end Papers.arxiv_1612_08154
