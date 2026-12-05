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

public import Papers.arxiv_1612_08154.ComplexityEnc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2 (Complexity): Product Intersection and Union in Logarithmic Space

This file formalizes the logarithmic-space complexity half of Theorem 2 of Angluin, Boker, and
Fisman (`arXiv:1612.08154`, `thm:fdfa-union-and-intersection`, `main.tex:395-442`), along with
exact semantic agreement for concrete product FDFAs (`FinFDFAPair.inter`, `FinFDFAPair.union`).

## Main definitions

- `Papers.arxiv_1612_08154.FinFDFAPair`: a pair of same-alphabet concrete FDFAs.
- `Papers.arxiv_1612_08154.encFinFDFAPair`: injective binary encoding of `FinFDFAPair`.
- `Papers.arxiv_1612_08154.FinFDFAPair.prod`, `.inter`, `.union`: product constructions.

## Main results

- `Papers.arxiv_1612_08154.FinFDFAPair.finFDFA_inter_correct`,
  `Papers.arxiv_1612_08154.FinFDFAPair.finFDFA_union_correct`: semantic correctness on saturated
  inputs.
- `Papers.arxiv_1612_08154.FinFDFAPair.finFDFA_inter_logSpace`,
  `Papers.arxiv_1612_08154.FinFDFAPair.finFDFA_union_logSpace`: Theorem 2 (logarithmic-space
  computability of intersection and union).
-/

namespace Papers.arxiv_1612_08154

open Cslib Turing Turing.MultiTapeTM Turing.CounterProgram
open Turing.CounterProgram.Instr Turing.CounterProgram.Expr

public section

/-- A pair of concrete finite FDFAs sharing the same alphabet size. -/
@[ext]
public structure FinFDFAPair : Type where
  /-- First FDFA. -/
  F₁ : FinFDFA
  /-- Second FDFA. -/
  F₂ : FinFDFA
  /-- Shared alphabet size. -/
  halpha : F₁.alpha = F₂.alpha

/-- Injective encoding of `FinFDFAPair` as `frame F₁.encode ++ F₂.encode`. -/
@[expose] public def encFinFDFAPair : FinFDFAPair ↪ List Bool :=
  ⟨fun P => frame P.F₁.encode ++ P.F₂.encode, by
    intro P Q h
    obtain ⟨h1, h2⟩ := frame_append_inj h
    have hF₁ := FinFDFA.encode_injective h1
    have hF₂ := FinFDFA.encode_injective h2
    exact FinFDFAPair.ext hF₁ hF₂⟩

/-- Evaluation of `encFinFDFAPair`. -/
public theorem encFinFDFAPair_apply (P : FinFDFAPair) :
    encFinFDFAPair P = frame P.F₁.encode ++ P.F₂.encode := rfl

namespace FinFDFAPair

/-- Swap the two FDFAs in a `FinFDFAPair`. -/
@[expose] public def swap (P : FinFDFAPair) : FinFDFAPair :=
  ⟨P.F₂, P.F₁, P.halpha.symm⟩

/-- Complement the second FDFA in a `FinFDFAPair`. -/
@[expose] public def complSnd (P : FinFDFAPair) : FinFDFAPair :=
  ⟨P.F₁, P.F₂.compl, P.halpha⟩

/-- First projection of `FinFDFAPair` is computable in logarithmic space. -/
public theorem fst_logSpace :
    ComputableInLogSpace (fun P : FinFDFAPair => P.F₁) encFinFDFAPair encFinFDFA :=
  ComputableInLogSpace.of_unframe fun P => by
    simp [encFinFDFAPair_apply, encFinFDFA_apply]

/-- Second projection of `FinFDFAPair` is computable in logarithmic space. -/
public theorem snd_logSpace :
    ComputableInLogSpace (fun P : FinFDFAPair => P.F₂) encFinFDFAPair encFinFDFA :=
  ComputableInLogSpace.of_dropFrame fun P => by
    simp [encFinFDFAPair_apply, encFinFDFA_apply]

/-- Swapping a `FinFDFAPair` is computable in logarithmic space. -/
public theorem swap_logSpace :
    ComputableInLogSpace FinFDFAPair.swap encFinFDFAPair encFinFDFAPair :=
  (ComputableInLogSpace.pair snd_logSpace fst_logSpace).congr fun P => by
    simp [encFinFDFAPair_apply, encPair_apply, encFinFDFA_apply, swap]

/-- Complementing the second component of a `FinFDFAPair` is computable in logarithmic space. -/
public theorem complSnd_logSpace :
    ComputableInLogSpace FinFDFAPair.complSnd encFinFDFAPair encFinFDFAPair :=
  (ComputableInLogSpace.pair fst_logSpace (finFDFA_compl_logSpace.comp snd_logSpace)).congr
    fun P => by simp [encFinFDFAPair_apply, encPair_apply, encFinFDFA_apply, complSnd]

/-- Row-major product FDFA (`isInter = true` for intersection, `false` for union). -/
@[expose] public def prod (isInter : Bool) (P : FinFDFAPair) : FinFDFA where
  alpha := P.F₁.alpha
  n := P.F₁.n * P.F₂.n
  k := P.F₁.k * P.F₂.k
  halpha := P.F₁.halpha
  hn := Nat.mul_pos P.F₁.hn P.F₂.hn
  hk := Nat.mul_pos P.F₁.hk P.F₂.hk
  initQ := ⟨P.F₁.initQ.val * P.F₂.n + P.F₂.initQ.val,
    mul_add_lt_mul P.F₁.initQ.isLt P.F₂.initQ.isLt⟩
  trQ q a :=
    let q₁ : Fin P.F₁.n := ⟨q.val / P.F₂.n, (Nat.div_lt_iff_lt_mul P.F₂.hn).mpr q.isLt⟩
    let q₂ : Fin P.F₂.n := ⟨q.val % P.F₂.n, Nat.mod_lt _ P.F₂.hn⟩
    let a₂ : Fin P.F₂.alpha := ⟨a.val, P.halpha ▸ a.isLt⟩
    let r₁ := P.F₁.trQ q₁ a
    let r₂ := P.F₂.trQ q₂ a₂
    ⟨r₁.val * P.F₂.n + r₂.val, mul_add_lt_mul r₁.isLt r₂.isLt⟩
  initP q :=
    let q₁ : Fin P.F₁.n := ⟨q.val / P.F₂.n, (Nat.div_lt_iff_lt_mul P.F₂.hn).mpr q.isLt⟩
    let q₂ : Fin P.F₂.n := ⟨q.val % P.F₂.n, Nat.mod_lt _ P.F₂.hn⟩
    let p₁ := P.F₁.initP q₁
    let p₂ := P.F₂.initP q₂
    ⟨p₁.val * P.F₂.k + p₂.val, mul_add_lt_mul p₁.isLt p₂.isLt⟩
  trP q p a :=
    let q₁ : Fin P.F₁.n := ⟨q.val / P.F₂.n, (Nat.div_lt_iff_lt_mul P.F₂.hn).mpr q.isLt⟩
    let q₂ : Fin P.F₂.n := ⟨q.val % P.F₂.n, Nat.mod_lt _ P.F₂.hn⟩
    let p₁ : Fin P.F₁.k := ⟨p.val / P.F₂.k, (Nat.div_lt_iff_lt_mul P.F₂.hk).mpr p.isLt⟩
    let p₂ : Fin P.F₂.k := ⟨p.val % P.F₂.k, Nat.mod_lt _ P.F₂.hk⟩
    let a₂ : Fin P.F₂.alpha := ⟨a.val, P.halpha ▸ a.isLt⟩
    let r₁ := P.F₁.trP q₁ p₁ a
    let r₂ := P.F₂.trP q₂ p₂ a₂
    ⟨r₁.val * P.F₂.k + r₂.val, mul_add_lt_mul r₁.isLt r₂.isLt⟩
  accP q p :=
    let q₁ : Fin P.F₁.n := ⟨q.val / P.F₂.n, (Nat.div_lt_iff_lt_mul P.F₂.hn).mpr q.isLt⟩
    let q₂ : Fin P.F₂.n := ⟨q.val % P.F₂.n, Nat.mod_lt _ P.F₂.hn⟩
    let p₁ : Fin P.F₁.k := ⟨p.val / P.F₂.k, (Nat.div_lt_iff_lt_mul P.F₂.hk).mpr p.isLt⟩
    let p₂ : Fin P.F₂.k := ⟨p.val % P.F₂.k, Nat.mod_lt _ P.F₂.hk⟩
    if isInter then P.F₁.accP q₁ p₁ && P.F₂.accP q₂ p₂
    else P.F₁.accP q₁ p₁ || P.F₂.accP q₂ p₂

/-- Concrete intersection of two same-alphabet FDFAs. -/
public abbrev inter (P : FinFDFAPair) : FinFDFA := P.prod true

/-- Concrete union of two same-alphabet FDFAs. -/
public abbrev union (P : FinFDFAPair) : FinFDFA := P.prod false

/-- Transport `P.F₂.toFDFA` to the alphabet `Fin P.F₁.alpha` along `P.halpha`. -/
@[expose] public def sndFDFA (P : FinFDFAPair) :
    FDFA (Fin P.F₂.n) (fun _ => Fin P.F₂.k) (Fin P.F₁.alpha) where
  leading := { start := P.F₂.initQ, tr := fun q a => P.F₂.trQ q ⟨a.val, P.halpha ▸ a.isLt⟩ }
  progress q :=
    { start := P.F₂.initP q
      tr := fun p a => P.F₂.trP q p ⟨a.val, P.halpha ▸ a.isLt⟩
      accept := { p | P.F₂.accP q p = true } }

/-- When `P.F₁.alpha = P.F₂.alpha` holds definitionally, `P.sndFDFA` is `P.F₂.toFDFA`. -/
public theorem sndFDFA_of_eq (F₁ F₂ : FinFDFA) (h : F₁.alpha = F₂.alpha) :
    (FinFDFAPair.mk F₁ F₂ h).sndFDFA.IsSaturated ↔ F₂.toFDFA.IsSaturated := by
  rcases F₂ with ⟨α₂, n₂, k₂, hα₂, hn₂, hk₂, iq₂, tq₂, ip₂, tp₂, ap₂⟩
  dsimp only at h
  subst h
  rfl

private def splitFin {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) (x : Fin (m₁ * m₂)) : Fin m₁ × Fin m₂ :=
  (⟨x.val / m₂, (Nat.div_lt_iff_lt_mul hm₂).mpr x.isLt⟩, ⟨x.val % m₂, Nat.mod_lt _ hm₂⟩)

private theorem splitFin_mk {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) (a : Fin m₁) (b : Fin m₂) :
    splitFin hm₂ ⟨a.val * m₂ + b.val, mul_add_lt_mul a.isLt b.isLt⟩ = (a, b) := by
  apply Prod.ext <;> apply Fin.ext
  · change (a.val * m₂ + b.val) / m₂ = a.val
    rw [Nat.mul_comm a.val m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
  · change (a.val * m₂ + b.val) % m₂ = b.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]

private def splitN (isInter : Bool) (P : FinFDFAPair) (q : Fin (P.prod isInter).n) :
    Fin P.F₁.n × Fin P.F₂.n :=
  splitFin P.F₂.hn q

private def splitK (isInter : Bool) (P : FinFDFAPair) (p : Fin (P.prod isInter).k) :
    Fin P.F₁.k × Fin P.F₂.k :=
  splitFin P.F₂.hk p

private theorem prod_mtr_leading (isInter : Bool) (P : FinFDFAPair)
    (q : Fin (P.prod isInter).n) (w : List (Fin (P.prod isInter).alpha)) :
    splitN isInter P ((P.prod isInter).toFDFA.leading.mtr q w) =
      (P.F₁.toFDFA.leading.mtr (splitN isInter P q).1 w,
       P.sndFDFA.leading.mtr (splitN isInter P q).2 w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change splitN isInter P ((P.prod isInter).toFDFA.leading.mtr
        ((P.prod isInter).toFDFA.leading.tr q a) w) =
      (P.F₁.toFDFA.leading.mtr (P.F₁.toFDFA.leading.tr (splitN isInter P q).1 a) w,
       P.sndFDFA.leading.mtr (P.sndFDFA.leading.tr (splitN isInter P q).2 a) w)
    rw [ih]
    have htr : splitN isInter P ((P.prod isInter).toFDFA.leading.tr q a) =
        (P.F₁.toFDFA.leading.tr (splitN isInter P q).1 a,
         P.sndFDFA.leading.tr (splitN isInter P q).2 a) :=
      splitFin_mk P.F₂.hn _ _
    rw [htr]

private theorem prod_mtr_progress (isInter : Bool) (P : FinFDFAPair)
    (q : Fin (P.prod isInter).n) (p : Fin (P.prod isInter).k)
    (w : List (Fin (P.prod isInter).alpha)) :
    splitK isInter P (((P.prod isInter).toFDFA.progress q).mtr p w) =
      ((P.F₁.toFDFA.progress (splitN isInter P q).1).mtr (splitK isInter P p).1 w,
       (P.sndFDFA.progress (splitN isInter P q).2).mtr (splitK isInter P p).2 w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change splitK isInter P (((P.prod isInter).toFDFA.progress q).mtr
        (((P.prod isInter).toFDFA.progress q).tr p a) w) =
      ((P.F₁.toFDFA.progress (splitN isInter P q).1).mtr
          ((P.F₁.toFDFA.progress (splitN isInter P q).1).tr (splitK isInter P p).1 a) w,
       (P.sndFDFA.progress (splitN isInter P q).2).mtr
          ((P.sndFDFA.progress (splitN isInter P q).2).tr (splitK isInter P p).2 a) w)
    rw [ih]
    have htr : splitK isInter P (((P.prod isInter).toFDFA.progress q).tr p a) =
        ((P.F₁.toFDFA.progress (splitN isInter P q).1).tr (splitK isInter P p).1 a,
         (P.sndFDFA.progress (splitN isInter P q).2).tr (splitK isInter P p).2 a) :=
      splitFin_mk P.F₂.hk _ _
    rw [htr]

private theorem language_prod_correct (isInter : Bool) (P : FinFDFAPair)
    (h1 : P.F₁.toFDFA.IsSaturated) (h2 : P.sndFDFA.IsSaturated) :
    (P.prod isInter).toFDFA.language =
      if isInter then P.F₁.toFDFA.language ∩ P.sndFDFA.language
      else P.F₁.toFDFA.language ∪ P.sndFDFA.language := by
  ext xy
  have hmem_prod : xy ∈ (P.prod isInter).toFDFA.language ↔ (P.prod isInter).toFDFA.Accepts xy :=
    FDFA.mem_language _ _
  let Q := (P.prod isInter).toFDFA.leading
  set norm := daNormalize Q xy
  have hloop := daNormalize_loop Q xy
  have hstartQ : splitN isInter P Q.start = (P.F₁.toFDFA.leading.start, P.sndFDFA.leading.start) :=
    splitFin_mk P.F₂.hn _ _
  have hloop_sp := congrArg (splitN isInter P) hloop
  dsimp only [Q] at hloop_sp hstartQ
  rw [prod_mtr_leading, prod_mtr_leading, hstartQ, Prod.mk.injEq] at hloop_sp
  have hacc1 : Automata.Acceptor.Accepts
      (P.F₁.toFDFA.progress (P.F₁.toFDFA.leading.mtr P.F₁.toFDFA.leading.start norm.pre)) norm.per ↔
      xy ∈ P.F₁.toFDFA.language := by
    have h := (FDFA.mem_language P.F₁.toFDFA norm).trans
      (P.F₁.toFDFA.accepts_of_loop norm hloop_sp.1)
    exact h.symm.trans (h1.mem_iff (daNormalize_toOmegaSequence Q xy))
  have hacc2 : Automata.Acceptor.Accepts
      (P.sndFDFA.progress (P.sndFDFA.leading.mtr P.sndFDFA.leading.start norm.pre)) norm.per ↔
      xy ∈ P.sndFDFA.language := by
    have h := (FDFA.mem_language P.sndFDFA norm).trans (P.sndFDFA.accepts_of_loop norm hloop_sp.2)
    exact h.symm.trans (h2.mem_iff (daNormalize_toOmegaSequence Q xy))
  have hacc_prod : (P.prod isInter).toFDFA.Accepts xy ↔
      (if isInter then xy ∈ P.F₁.toFDFA.language ∧ xy ∈ P.sndFDFA.language
       else xy ∈ P.F₁.toFDFA.language ∨ xy ∈ P.sndFDFA.language) := by
    rw [FDFA.accepts_iff]
    set q := Q.mtr Q.start norm.pre
    have hq_sp : splitN isInter P q =
        (P.F₁.toFDFA.leading.mtr P.F₁.toFDFA.leading.start norm.pre,
         P.sndFDFA.leading.mtr P.sndFDFA.leading.start norm.pre) := by
      rw [prod_mtr_leading, hstartQ]
    set r := ((P.prod isInter).toFDFA.progress q).mtr ((P.prod isInter).toFDFA.progress q).start
      norm.per
    have hstartP : splitK isInter P ((P.prod isInter).toFDFA.progress q).start =
        ((P.F₁.toFDFA.progress (splitN isInter P q).1).start,
         (P.sndFDFA.progress (splitN isInter P q).2).start) :=
      splitFin_mk P.F₂.hk _ _
    have hr_sp : splitK isInter P r =
        ((P.F₁.toFDFA.progress (splitN isInter P q).1).mtr
            (P.F₁.toFDFA.progress (splitN isInter P q).1).start norm.per,
         (P.sndFDFA.progress (splitN isInter P q).2).mtr
            (P.sndFDFA.progress (splitN isInter P q).2).start norm.per) := by
      rw [prod_mtr_progress, hstartP]
    have h1' : P.F₁.accP (splitN isInter P q).1 (splitK isInter P r).1 = true ↔
        xy ∈ P.F₁.toFDFA.language := by
      rw [← hacc1, hr_sp, hq_sp]; rfl
    have h2' : P.F₂.accP (splitN isInter P q).2 (splitK isInter P r).2 = true ↔
        xy ∈ P.sndFDFA.language := by
      rw [← hacc2, hr_sp, hq_sp]; rfl
    change ((if isInter then P.F₁.accP (splitN isInter P q).1 (splitK isInter P r).1 &&
        P.F₂.accP (splitN isInter P q).2 (splitK isInter P r).2
      else P.F₁.accP (splitN isInter P q).1 (splitK isInter P r).1 ||
        P.F₂.accP (splitN isInter P q).2 (splitK isInter P r).2) = true) ↔ _
    cases isInter <;> simp [h1', h2']
  refine hmem_prod.trans (hacc_prod.trans ?_)
  cases isInter <;> rfl

/-- **Theorem 2 (correctness of concrete intersection, `main.tex:395-442`)**. -/
public theorem finFDFA_inter_correct (P : FinFDFAPair)
    (h1 : P.F₁.toFDFA.IsSaturated) (h2 : P.sndFDFA.IsSaturated) :
    P.inter.toFDFA.IsSaturated ∧
    P.inter.toFDFA.size = (P.F₁.n * P.F₂.n, P.F₁.k * P.F₂.k) ∧
    P.inter.toFDFA.language = P.F₁.toFDFA.language ∩ P.sndFDFA.language := by
  have hlang : P.inter.toFDFA.language = P.F₁.toFDFA.language ∩ P.sndFDFA.language :=
    language_prod_correct true P h1 h2
  refine ⟨?_, P.inter.size_toFDFA, hlang⟩
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ heq
  have hp1 : p₁ ∈ P.inter.toFDFA.language ↔ p₁ ∈ P.F₁.toFDFA.language ∧ p₁ ∈ P.sndFDFA.language :=
    Set.ext_iff.mp hlang p₁
  have hp2 : p₂ ∈ P.inter.toFDFA.language ↔ p₂ ∈ P.F₁.toFDFA.language ∧ p₂ ∈ P.sndFDFA.language :=
    Set.ext_iff.mp hlang p₂
  exact hp1.trans ((and_congr (h1.mem_iff heq) (h2.mem_iff heq)).trans hp2.symm)

/-- **Theorem 2 (correctness of concrete union, `main.tex:395-442`)**. -/
public theorem finFDFA_union_correct (P : FinFDFAPair)
    (h1 : P.F₁.toFDFA.IsSaturated) (h2 : P.sndFDFA.IsSaturated) :
    P.union.toFDFA.IsSaturated ∧
    P.union.toFDFA.size = (P.F₁.n * P.F₂.n, P.F₁.k * P.F₂.k) ∧
    P.union.toFDFA.language = P.F₁.toFDFA.language ∪ P.sndFDFA.language := by
  have hlang : P.union.toFDFA.language = P.F₁.toFDFA.language ∪ P.sndFDFA.language :=
    language_prod_correct false P h1 h2
  refine ⟨?_, P.union.size_toFDFA, hlang⟩
  rw [FDFA.isSaturated_iff]
  intro p₁ p₂ heq
  have hp1 : p₁ ∈ P.union.toFDFA.language ↔ p₁ ∈ P.F₁.toFDFA.language ∨ p₁ ∈ P.sndFDFA.language :=
    Set.ext_iff.mp hlang p₁
  have hp2 : p₂ ∈ P.union.toFDFA.language ↔ p₂ ∈ P.F₁.toFDFA.language ∨ p₂ ∈ P.sndFDFA.language :=
    Set.ext_iff.mp hlang p₂
  exact hp1.trans ((or_congr (h1.mem_iff heq) (h2.mem_iff heq)).trans hp2.symm)

/-! ### Logspace writer for `FinFDFAPair.prod` -/

private theorem range_mul_flatMap {α : Type*} (m₁ m₂ : ℕ) (f : ℕ → List α) :
    (List.range (m₁ * m₂)).flatMap f =
      (List.range m₁).flatMap fun i => (List.range m₂).flatMap fun j => f (i * m₂ + j) := by
  induction m₁ with
  | zero => simp
  | succ m₁ ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]

private theorem finRange_flatMap_eq_range {α : Type*} (m : ℕ) (f : ℕ → List α) :
    (List.finRange m).flatMap (fun i => f i.val) = (List.range m).flatMap f := by
  have hr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [← hr, List.flatMap_map]

private theorem flatMap_fin_eq_range_pair {α : Type*} (m₁ m₂ : ℕ)
    (f : Fin (m₁ * m₂) → List α) :
    (List.finRange (m₁ * m₂)).flatMap f =
      (List.range m₁).flatMap fun i => (List.range m₂).flatMap fun j =>
        if h : i < m₁ ∧ j < m₂ then f ⟨i * m₂ + j, mul_add_lt_mul h.1 h.2⟩ else [] := by
  have hr : (List.finRange (m₁ * m₂)).flatMap f =
      (List.range (m₁ * m₂)).flatMap fun x => if hx : x < m₁ * m₂ then f ⟨x, hx⟩ else [] := by
    rw [← finRange_flatMap_eq_range]
    refine List.flatMap_congr fun x _ => by simp [x.isLt]
  rw [hr, range_mul_flatMap]
  refine List.flatMap_congr fun i hi => List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hi hj
  simp [hi, hj, mul_add_lt_mul hi hj]

private theorem flatMap_ofFn_pair {α : Type*} (m₁ m₂ : ℕ)
    (g : Fin (m₁ * m₂) → Bool) (h : Bool → List α) :
    (List.ofFn g).flatMap h =
      (List.range m₁).flatMap fun i => (List.range m₂).flatMap fun j =>
        if hc : i < m₁ ∧ j < m₂ then h (g ⟨i * m₂ + j, mul_add_lt_mul hc.1 hc.2⟩) else [] := by
  rw [List.ofFn_eq_map, List.flatMap_map]
  exact flatMap_fin_eq_range_pair m₁ m₂ (fun x => h (g x))

private theorem div_mod_pair {m₁ m₂ i j : ℕ} (_hi : i < m₁) (hj : j < m₂) :
    (i * m₂ + j) / m₂ = i ∧ (i * m₂ + j) % m₂ = j := by
  have hm₂ : 0 < m₂ := by omega
  exact ⟨by rw [Nat.mul_comm i m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt hj, Nat.add_zero],
    by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]⟩

private theorem pair_eq_iff {m₂ a₁ a₂ b₁ b₂ : ℕ} (ha₂ : a₂ < m₂) (hb₂ : b₂ < m₂) :
    (a₁ * m₂ + a₂ = b₁ * m₂ + b₂) ↔ (a₁ = b₁ ∧ a₂ = b₂) := by
  constructor
  · intro h
    have h1 := congrArg (· / m₂) h
    have h2 := congrArg (· % m₂) h
    have hm₂ : 0 < m₂ := by omega
    rw [Nat.mul_comm a₁ m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt ha₂, Nat.add_zero,
      Nat.mul_comm b₁ m₂, Nat.mul_add_div hm₂, Nat.div_eq_of_lt hb₂, Nat.add_zero] at h1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha₂,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb₂] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Code emitting `[true, b₁ && b₂]` from two input bit addresses `e₁, e₂`, continuing at `exit`
(6 instructions). -/
private def emitFramedAndCode (b : ℕ) (e₁ e₂ : Expr) (exit : ℕ) : List Instr :=
  [read e₁ (b + 1) (b + 4) (b + 4),
   read e₂ (b + 2) (b + 4) (b + 4),
   emit true (b + 3),
   emit true exit,
   emit true (b + 5),
   emit false exit]

private theorem reachesOut_emitFramedAndCode {P : CounterProgram} {w : List Bool} {B b exit : ℕ}
    {e₁ e₂ : Expr} {b₁ b₂ : Bool} (hcode : P.CodeAt b (emitFramedAndCode b e₁ e₂ exit))
    {regs : List ℕ} (hB : ∀ r ∈ regs, r ≤ B)
    (h1 : w[e₁.eval regs]? = some b₁) (h2 : w[e₂.eval regs]? = some b₂) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs) [true, b₁ && b₂] := by
  have hi (i : ℕ) (h : i < 6) := hcode i (by simpa [emitFramedAndCode] using h)
  refine ReachesOut.read (hi 0 (by omega)) hB ?_
  rw [h1]
  cases b₁
  · simp only [readLabel, Bool.false_and]
    exact ReachesOut.emit (hi 4 (by omega)) hB (ReachesOut.emit (hi 5 (by omega)) hB (.refl _))
  · simp only [readLabel, Bool.true_and]
    refine ReachesOut.read (hi 1 (by omega)) hB ?_
    rw [h2]
    cases b₂
    · simp only [readLabel]
      exact ReachesOut.emit (hi 4 (by omega)) hB (ReachesOut.emit (hi 5 (by omega)) hB (.refl _))
    · simp only [readLabel]
      exact ReachesOut.emit (hi 2 (by omega)) hB (ReachesOut.emit (hi 3 (by omega)) hB (.refl _))

/-- Code emitting `[if isInter then b₁ && b₂ else b₁ || b₂]` from two input bit addresses `e₁, e₂`,
continuing at `exit` (4 instructions). -/
private def emitRawOpCode (isInter : Bool) (b : ℕ) (e₁ e₂ : Expr) (exit : ℕ) : List Instr :=
  if isInter then
    [read e₁ (b + 1) (b + 3) (b + 3),
     read e₂ (b + 2) (b + 3) (b + 3),
     emit true exit,
     emit false exit]
  else
    [read e₁ (b + 2) (b + 1) (b + 1),
     read e₂ (b + 2) (b + 3) (b + 3),
     emit true exit,
     emit false exit]

private theorem reachesOut_emitRawOpCode {P : CounterProgram} {w : List Bool} {B b exit : ℕ}
    {isInter : Bool} {e₁ e₂ : Expr} {b₁ b₂ : Bool}
    (hcode : P.CodeAt b (emitRawOpCode isInter b e₁ e₂ exit))
    {regs : List ℕ} (hB : ∀ r ∈ regs, r ≤ B)
    (h1 : w[e₁.eval regs]? = some b₁) (h2 : w[e₂.eval regs]? = some b₂) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs)
      [if isInter then b₁ && b₂ else b₁ || b₂] := by
  cases isInter
  · have hi (i : ℕ) (h : i < 4) := hcode i (by simpa [emitRawOpCode] using h)
    refine ReachesOut.read (hi 0 (by omega)) hB ?_
    rw [h1]
    cases b₁
    · simp only [readLabel, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      refine ReachesOut.read (hi 1 (by omega)) hB ?_
      rw [h2]
      cases b₂
      · exact ReachesOut.emit (hi 3 (by omega)) hB (.refl _)
      · exact ReachesOut.emit (hi 2 (by omega)) hB (.refl _)
    · simp only [readLabel, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      exact ReachesOut.emit (hi 2 (by omega)) hB (.refl _)
  · have hi (i : ℕ) (h : i < 4) := hcode i (by simpa [emitRawOpCode] using h)
    refine ReachesOut.read (hi 0 (by omega)) hB ?_
    rw [h1]
    cases b₁
    · simp only [readLabel, Bool.false_and, ↓reduceIte]
      exact ReachesOut.emit (hi 3 (by omega)) hB (.refl _)
    · simp only [readLabel, Bool.true_and, ↓reduceIte]
      refine ReachesOut.read (hi 1 (by omega)) hB ?_
      rw [h2]
      cases b₂
      · exact ReachesOut.emit (hi 3 (by omega)) hB (.refl _)
      · exact ReachesOut.emit (hi 2 (by omega)) hB (.refl _)

private def exprF1Struct (e : Expr) : Expr := add (mul (const 4) e) (const 3)

private def exprF1Acc (idx : Expr) : Expr :=
  add (add (mul (const 4) (exprStructLen (reg 0) (reg 1) (reg 2))) (mul (const 2) idx)) (const 3)

private def exprF2Struct (e : Expr) : Expr := add (add (reg 3) (mul (const 2) e)) (const 1)

private def exprF2Acc (idx : Expr) : Expr :=
  add (add (add (reg 3) (mul (const 2) (exprStructLen (reg 0) (reg 4) (reg 5)))) (const 1)) idx

/-- Counter program computing `FinFDFAPair.prod isInter` in logarithmic space (registers `0..12`:
`alpha, n₁, k₁, off₂, n₂, k₂, q₁, q₂, p₁, p₂, a, x₁, x₂`). -/
private def prodWriter (isInter : Bool) : CounterProgram where
  code := List.flatten [
    [read (exprF1Struct (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0,
     read (exprF1Struct (add (add (reg 0) (const 1)) (reg 1))) 3 4 4,
     assign 1 (add (reg 1) (const 1)) 2,
     read (exprF1Struct (add (add (add (add (reg 0) (const 1)) (reg 1)) (const 1)) (reg 2)))
       5 6 6,
     assign 2 (add (reg 2) (const 1)) 4,
     assign 3 (add (mul (const 2) (exprEncLen (reg 0) (reg 1) (reg 2))) (const 1)) 7,
     read (exprF2Struct (add (add (reg 0) (const 1)) (reg 4))) 8 9 9,
     assign 4 (add (reg 4) (const 1)) 7,
     read (exprF2Struct (add (add (add (add (reg 0) (const 1)) (reg 4)) (const 1)) (reg 5)))
       10 11 11,
     assign 5 (add (reg 5) (const 1)) 9],
    emitFramedUnaryCode 11 6 (reg 0),
    emitFramedUnaryCode 18 6 (mul (reg 1) (reg 4)),
    emitFramedUnaryCode 25 6 (mul (reg 2) (reg 5)),
    forCode 32 6 (reg 1) 35 44,
    forCode 35 7 (reg 4) 38 34,
    emitFramedAndCode 38
      (exprF1Struct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 6)))
      (exprF2Struct (add (exprOffInitQ (reg 0) (reg 4) (reg 5)) (reg 7))) 37,
    forCode 44 6 (reg 1) 47 65,
    forCode 47 7 (reg 4) 50 46,
    forCode 50 10 (reg 0) 53 49,
    forCode 53 11 (reg 1) 56 52,
    forCode 56 12 (reg 4) 59 55,
    emitFramedAndCode 59
      (exprF1Struct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 6) (reg 0)) (reg 10)) (reg 1)) (reg 11))))
      (exprF2Struct (add (exprOffTrQ (reg 0) (reg 4) (reg 5))
        (add (mul (add (mul (reg 7) (reg 0)) (reg 10)) (reg 4)) (reg 12)))) 58,
    forCode 65 6 (reg 1) 68 83,
    forCode 68 7 (reg 4) 71 67,
    forCode 71 8 (reg 2) 74 70,
    forCode 74 9 (reg 5) 77 73,
    emitFramedAndCode 77
      (exprF1Struct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
        (add (mul (reg 6) (reg 2)) (reg 8))))
      (exprF2Struct (add (exprOffInitP (reg 0) (reg 4) (reg 5))
        (add (mul (reg 7) (reg 5)) (reg 9)))) 76,
    forCode 83 6 (reg 1) 86 110,
    forCode 86 7 (reg 4) 89 85,
    forCode 89 8 (reg 2) 92 88,
    forCode 92 9 (reg 5) 95 91,
    forCode 95 10 (reg 0) 98 94,
    forCode 98 11 (reg 2) 101 97,
    forCode 101 12 (reg 5) 104 100,
    emitFramedAndCode 104
      (exprF1Struct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 6) (reg 2)) (reg 8)) (reg 0)) (reg 10)) (reg 2))
          (reg 11))))
      (exprF2Struct (add (exprOffTrP (reg 0) (reg 4) (reg 5))
        (add (mul (add (mul (add (mul (reg 7) (reg 5)) (reg 9)) (reg 0)) (reg 10)) (reg 5))
          (reg 12)))) 103,
    [emit false 111],
    forCode 111 6 (reg 1) 114 127,
    forCode 114 7 (reg 4) 117 113,
    forCode 117 8 (reg 2) 120 116,
    forCode 120 9 (reg 5) 123 119,
    emitRawOpCode isInter 123
      (exprF1Acc (add (mul (reg 6) (reg 2)) (reg 8)))
      (exprF2Acc (add (mul (reg 7) (reg 5)) (reg 9))) 122,
    [halt []]]
  registers := 13

private theorem getElem?_pair_F1_struct (P : FinFDFAPair) {i : ℕ}
    (hi : i < FinFDFA.structLen P.F₁.alpha P.F₁.n P.F₁.k) :
    (encFinFDFAPair P)[4 * i + 3]? = P.F₁.structBits[i]? := by
  have hlt1 : 2 * i + 1 < P.F₁.encode.length := by
    rw [FinFDFA.length_encode, FinFDFA.encLen_eq_closed]; omega
  rw [encFinFDFAPair_apply, List.getElem?_append_left (by rw [length_frame]; omega),
    show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega, getElem?_frame_two_mul_add_one hlt1,
    P.F₁.getElem?_encode_struct hi]

private theorem getElem?_pair_F1_acc (P : FinFDFAPair) {q p : ℕ}
    (hq : q < P.F₁.n) (hp : p < P.F₁.k) :
    (encFinFDFAPair P)[4 * FinFDFA.structLen P.F₁.alpha P.F₁.n P.F₁.k +
        2 * (q * P.F₁.k + p) + 3]? = some (P.F₁.accP ⟨q, hq⟩ ⟨p, hp⟩) := by
  have hqp : q * P.F₁.k + p < P.F₁.n * P.F₁.k := mul_add_lt_mul hq hp
  have hlt1 : 2 * FinFDFA.structLen P.F₁.alpha P.F₁.n P.F₁.k + 1 + (q * P.F₁.k + p) <
      P.F₁.encode.length := by
    rw [FinFDFA.length_encode, FinFDFA.encLen_eq_closed]; omega
  rw [encFinFDFAPair_apply, List.getElem?_append_left (by rw [length_frame]; omega),
    show 4 * FinFDFA.structLen P.F₁.alpha P.F₁.n P.F₁.k + 2 * (q * P.F₁.k + p) + 3 =
      2 * (2 * FinFDFA.structLen P.F₁.alpha P.F₁.n P.F₁.k + 1 + (q * P.F₁.k + p)) + 1 by omega,
    getElem?_frame_two_mul_add_one hlt1, P.F₁.getElem?_encode_accP hq hp]

private theorem getElem?_pair_F2_struct (P : FinFDFAPair) {i : ℕ}
    (hi : i < FinFDFA.structLen P.F₂.alpha P.F₂.n P.F₂.k) :
    (encFinFDFAPair P)[2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1 + (2 * i) + 1]? =
      P.F₂.structBits[i]? := by
  rw [encFinFDFAPair_apply, List.getElem?_append_right (by
      rw [length_frame, FinFDFA.length_encode]; omega),
    length_frame, FinFDFA.length_encode,
    show 2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1 + 2 * i + 1 -
      (2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1) = 2 * i + 1 by omega]
  exact P.F₂.getElem?_encode_struct hi

private theorem getElem?_pair_F2_acc (P : FinFDFAPair) {q p : ℕ}
    (hq : q < P.F₂.n) (hp : p < P.F₂.k) :
    (encFinFDFAPair P)[2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1 +
        2 * FinFDFA.structLen P.F₂.alpha P.F₂.n P.F₂.k + 1 + (q * P.F₂.k + p)]? =
      some (P.F₂.accP ⟨q, hq⟩ ⟨p, hp⟩) := by
  rw [encFinFDFAPair_apply, List.getElem?_append_right (by
      rw [length_frame, FinFDFA.length_encode]; omega),
    length_frame, FinFDFA.length_encode,
    show 2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1 +
        2 * FinFDFA.structLen P.F₂.alpha P.F₂.n P.F₂.k + 1 + (q * P.F₂.k + p) -
        (2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1) =
        2 * FinFDFA.structLen P.F₂.alpha P.F₂.n P.F₂.k + 1 + (q * P.F₂.k + p) by omega]
  exact P.F₂.getElem?_encode_accP hq hp

/-- Header-invariant predicate for `prodWriter` registers `0..5`. -/
private def ProdHdr (P : FinFDFAPair) (B : ℕ) (regs : List ℕ) : Prop :=
  regs.length = 13 ∧
  regs.getD 0 0 = P.F₁.alpha ∧ regs.getD 1 0 = P.F₁.n ∧ regs.getD 2 0 = P.F₁.k ∧
  regs.getD 3 0 = 2 * FinFDFA.encLen P.F₁.alpha P.F₁.n P.F₁.k + 1 ∧
  regs.getD 4 0 = P.F₂.n ∧ regs.getD 5 0 = P.F₂.k ∧
  ∀ r ∈ regs, r ≤ B

private theorem prodHdr_of_pres {P : FinFDFAPair} {B : ℕ} {regs regs' : List ℕ}
    (h : ProdHdr P B regs) (hlen : regs'.length = 13)
    (hpres : ∀ i < 6, regs'.getD i 0 = regs.getD i 0) (hB : ∀ r ∈ regs', r ≤ B) :
    ProdHdr P B regs' :=
  ⟨hlen, (hpres 0 (by omega)).trans h.2.1, (hpres 1 (by omega)).trans h.2.2.1,
    (hpres 2 (by omega)).trans h.2.2.2.1, (hpres 3 (by omega)).trans h.2.2.2.2.1,
    (hpres 4 (by omega)).trans h.2.2.2.2.2.1, (hpres 5 (by omega)).trans h.2.2.2.2.2.2.1, hB⟩

/-- Expected framed output for `initQ`, `trQ`, `initP`, `trP`, and raw `accP`. -/
private def prodInitQOut (P : FinFDFAPair) : List Bool :=
  (List.range P.F₁.n).flatMap fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
    if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n then
      [true, decide (P.F₁.initQ = ⟨q₁, h.1⟩) && decide (P.F₂.initQ = ⟨q₂, h.2⟩)]
    else []

private def prodTrQOut (P : FinFDFAPair) : List Bool :=
  (List.range P.F₁.n).flatMap fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
    (List.range P.F₁.alpha).flatMap fun a => (List.range P.F₁.n).flatMap fun x₁ =>
      (List.range P.F₂.n).flatMap fun x₂ =>
        if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
          [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
            decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)]
        else []

private def prodInitPOut (P : FinFDFAPair) : List Bool :=
  (List.range P.F₁.n).flatMap fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
    (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
      if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
        [true, decide (P.F₁.initP ⟨q₁, h.1⟩ = ⟨p₁, h.2.2.1⟩) &&
          decide (P.F₂.initP ⟨q₂, h.2.1⟩ = ⟨p₂, h.2.2.2⟩)]
      else []

private def prodTrPOut (P : FinFDFAPair) : List Bool :=
  (List.range P.F₁.n).flatMap fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
    (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
      (List.range P.F₁.alpha).flatMap fun a => (List.range P.F₁.k).flatMap fun x₁ =>
        (List.range P.F₂.k).flatMap fun x₂ =>
          if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
              a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
            [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                ⟨x₁, h.2.2.2.2.2.1⟩) &&
              decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩ ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ =
                ⟨x₂, h.2.2.2.2.2.2⟩)]
          else []

private def prodAccPOut (isInter : Bool) (P : FinFDFAPair) : List Bool :=
  (List.range P.F₁.n).flatMap fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
    (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
      if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
        [if isInter then P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ && P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩
         else P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ || P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩]
      else []

private theorem encode_prod_decomp (isInter : Bool) (P : FinFDFAPair) :
    (P.prod isInter).encode =
      ((List.replicate P.F₁.alpha true ++ [false]).flatMap fun c => [true, c]) ++
      ((List.replicate (P.F₁.n * P.F₂.n) true ++ [false]).flatMap fun c => [true, c]) ++
      ((List.replicate (P.F₁.k * P.F₂.k) true ++ [false]).flatMap fun c => [true, c]) ++
      prodInitQOut P ++ prodTrQOut P ++ prodInitPOut P ++ prodTrPOut P ++ [false] ++
      prodAccPOut isInter P := by
  have hdec : ∀ (p q : Prop) [Decidable p] [Decidable q],
      decide (p ∧ q) = (decide p && decide q) := fun p q _ _ => by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hfinRange : ∀ {m : ℕ} (f : Fin m → List Bool),
      (List.finRange m).flatMap f =
        (List.range m).flatMap fun a => if ha : a < m then f ⟨a, ha⟩ else [] := by
    intro m f
    rw [← finRange_flatMap_eq_range (f := fun a => if ha : a < m then f ⟨a, ha⟩ else [])]
    exact List.flatMap_congr fun a _ => by simp [a.isLt]
  have h1 : (P.prod isInter).initQBits.flatMap (fun b => [true, b]) = prodInitQOut P := by
    rw [FinFDFA.initQBits_flatMap]
    dsimp only [prod]
    rw [flatMap_ofFn_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun q₁ hq₁ => List.flatMap_congr fun q₂ hq₂ => ?_
    rw [List.mem_range] at hq₁ hq₂
    simp only [hq₁, hq₂, and_self, ↓reduceDIte, Fin.ext_iff,
      pair_eq_iff P.F₂.initQ.isLt hq₂, hdec]
  have h2 : (P.prod isInter).trQBits.flatMap (fun b => [true, b]) = prodTrQOut P := by
    rw [FinFDFA.trQBits_flatMap]
    dsimp only [prod]
    rw [flatMap_fin_eq_range_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun q₁ hq₁ => List.flatMap_congr fun q₂ hq₂ => ?_
    rw [List.mem_range] at hq₁ hq₂
    simp only [hq₁, hq₂, and_self, ↓reduceDIte]
    rw [hfinRange]
    refine List.flatMap_congr fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [ha, ↓reduceDIte]
    rw [flatMap_ofFn_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun x₁ hx₁ => List.flatMap_congr fun x₂ hx₂ => ?_
    rw [List.mem_range] at hx₁ hx₂
    obtain ⟨hd, hm⟩ := div_mod_pair hq₁ hq₂
    simp only [hx₁, hx₂, and_self, ↓reduceDIte, Fin.ext_iff, hd, hm,
      pair_eq_iff (P.F₂.trQ _ _).isLt hx₂, hdec]
  have h3 : (P.prod isInter).initPBits.flatMap (fun b => [true, b]) = prodInitPOut P := by
    rw [FinFDFA.initPBits_flatMap]
    dsimp only [prod]
    rw [flatMap_fin_eq_range_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun q₁ hq₁ => List.flatMap_congr fun q₂ hq₂ => ?_
    rw [List.mem_range] at hq₁ hq₂
    simp only [hq₁, hq₂, and_self, ↓reduceDIte]
    rw [flatMap_ofFn_pair P.F₁.k P.F₂.k]
    refine List.flatMap_congr fun p₁ hp₁ => List.flatMap_congr fun p₂ hp₂ => ?_
    rw [List.mem_range] at hp₁ hp₂
    obtain ⟨hd, hm⟩ := div_mod_pair hq₁ hq₂
    simp only [hp₁, hp₂, and_self, ↓reduceDIte, Fin.ext_iff, hd, hm,
      pair_eq_iff (P.F₂.initP _).isLt hp₂, hdec]
  have h4 : (P.prod isInter).trPBits.flatMap (fun b => [true, b]) = prodTrPOut P := by
    rw [FinFDFA.trPBits_flatMap]
    dsimp only [prod]
    rw [flatMap_fin_eq_range_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun q₁ hq₁ => List.flatMap_congr fun q₂ hq₂ => ?_
    rw [List.mem_range] at hq₁ hq₂
    simp only [hq₁, hq₂, and_self, ↓reduceDIte]
    rw [flatMap_fin_eq_range_pair P.F₁.k P.F₂.k]
    refine List.flatMap_congr fun p₁ hp₁ => List.flatMap_congr fun p₂ hp₂ => ?_
    rw [List.mem_range] at hp₁ hp₂
    simp only [hp₁, hp₂, and_self, ↓reduceDIte]
    rw [hfinRange]
    refine List.flatMap_congr fun a ha => ?_
    rw [List.mem_range] at ha
    simp only [ha, ↓reduceDIte]
    rw [flatMap_ofFn_pair P.F₁.k P.F₂.k]
    refine List.flatMap_congr fun x₁ hx₁ => List.flatMap_congr fun x₂ hx₂ => ?_
    rw [List.mem_range] at hx₁ hx₂
    obtain ⟨hdq, hmq⟩ := div_mod_pair hq₁ hq₂
    obtain ⟨hdp, hmp⟩ := div_mod_pair hp₁ hp₂
    simp only [hx₁, hx₂, and_self, ↓reduceDIte, Fin.ext_iff,
      hdq, hmq, hdp, hmp, pair_eq_iff (P.F₂.trP _ _ _).isLt hx₂, hdec]
  have h5 : (P.prod isInter).accPBits = prodAccPOut isInter P := by
    rw [FinFDFA.accPBits_eq_flatMap_single]
    dsimp only [prod]
    rw [flatMap_fin_eq_range_pair P.F₁.n P.F₂.n]
    refine List.flatMap_congr fun q₁ hq₁ => List.flatMap_congr fun q₂ hq₂ => ?_
    rw [List.mem_range] at hq₁ hq₂
    simp only [hq₁, hq₂, and_self, ↓reduceDIte]
    rw [flatMap_ofFn_pair P.F₁.k P.F₂.k]
    refine List.flatMap_congr fun p₁ hp₁ => List.flatMap_congr fun p₂ hp₂ => ?_
    rw [List.mem_range] at hp₁ hp₂
    obtain ⟨hdq, hmq⟩ := div_mod_pair hq₁ hq₂
    obtain ⟨hdp, hmp⟩ := div_mod_pair hp₁ hp₂
    simp only [hp₁, hp₂, and_self, ↓reduceDIte, hdq, hmq, hdp, hmp]
  rw [(P.prod isInter).encode_eq_parts, h1, h2, h3, h4, h5]
  rfl

private theorem forCode_nest_step {P : CounterProgram} {w : List Bool} {B u₁ u₂ pc₁ pc₂ : ℕ}
    {rg₁ rg₂ rg₃ : List ℕ} {out : List Bool} {val : ℕ} (hu : u₁ < u₂)
    (hr : P.ReachesOut w (P.Active B) (pc₁, rg₂) (pc₂, rg₃) out)
    (hl₃ : rg₃.length = rg₂.length) (hl₂ : rg₂.length = rg₁.length)
    (hp₃ : ∀ i < u₂, rg₃.getD i 0 = rg₂.getD i 0)
    (hp₂ : ∀ i < u₁, rg₂.getD i 0 = rg₁.getD i 0)
    (hv : rg₂.getD u₁ 0 = val) (hB₃ : ∀ r ∈ rg₃, r ≤ B) :
    ∃ rg', P.ReachesOut w (P.Active B) (pc₁, rg₂) (pc₂, rg') out ∧
      rg'.length = rg₁.length ∧ (∀ i < u₁, rg'.getD i 0 = rg₁.getD i 0) ∧
      rg'.getD u₁ 0 = val ∧ ∀ r ∈ rg', r ≤ B :=
  ⟨rg₃, hr, hl₃.trans hl₂, fun i hi => (hp₃ i (lt_trans hi hu)).trans (hp₂ i hi),
    (hp₃ u₁ hu).trans hv, hB₃⟩

private theorem prodHdr_preserve_q12 {P : FinFDFAPair} {B q₁ q₂ : ℕ} {rg₂ rg₃ : List ℕ}
    (hh₂ : ProdHdr P B rg₂) (hl : rg₃.length = 13)
    (hp : ∀ i < 8, rg₃.getD i 0 = rg₂.getD i 0)
    (hq₁ : rg₂.getD 6 0 = q₁) (hq₂ : rg₂.getD 7 0 = q₂) (hB : ∀ r ∈ rg₃, r ≤ B) :
    ProdHdr P B rg₃ ∧ rg₃.getD 6 0 = q₁ ∧ rg₃.getD 7 0 = q₂ :=
  ⟨prodHdr_of_pres hh₂ hl (fun i hi => hp i (by omega)) hB,
    (hp 6 (by omega)).trans hq₁, (hp 7 (by omega)).trans hq₂⟩

/-- Stage 2 (`32..44`): emit framed `initQ`. -/
private theorem reachesOut_prod_initQ (isInter : Bool) (P : FinFDFAPair) {B : ℕ}
    (hB_sz : P.F₁.n ≤ B ∧ P.F₂.n ≤ B) {regs : List ℕ} (hhdr : ProdHdr P B regs) :
    ∃ regs', (prodWriter isInter).ReachesOut (encFinFDFAPair P)
        ((prodWriter isInter).Active B) (32, regs) (44, regs') (prodInitQOut P) ∧
      ProdHdr P B regs' := by
  have hc32 : (prodWriter isInter).CodeAt 32 (forCode 32 6 (reg 1) 35 44) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc35 : (prodWriter isInter).CodeAt 35 (forCode 35 7 (reg 4) 38 34) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc38 : (prodWriter isInter).CodeAt 38 (emitFramedAndCode 38
      (exprF1Struct (add (exprOffInitQ (reg 0) (reg 1) (reg 2)) (reg 6)))
      (exprF2Struct (add (exprOffInitQ (reg 0) (reg 4) (reg 5)) (reg 7))) 37) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hrlen : regs.length = 13 := hhdr.1
  have hα₂ : P.F₂.alpha = P.F₁.alpha := P.halpha.symm
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc32 hB_sz.1
    regs (by omega) hhdr.2.2.2.2.2.2.2 (fun rg _ hp => (hp 1 (by omega)).trans hhdr.2.2.1)
    (fun q₁ => (List.range P.F₂.n).flatMap fun q₂ =>
      if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n then
        [true, decide (P.F₁.initQ = ⟨q₁, h.1⟩) && decide (P.F₂.initQ = ⟨q₂, h.2⟩)] else [])
    (fun q₁ hq₁ rg1 hl1 hp1 hq1r hB1 => by
      have hh1 := prodHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc35
        hB_sz.2 rg1 (by omega) hB1
        (fun rg _ hp => (hp 4 (by omega)).trans hh1.2.2.2.2.2.1)
        (fun q₂ => if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n then
          [true, decide (P.F₁.initQ = ⟨q₁, h.1⟩) && decide (P.F₂.initQ = ⟨q₂, h.2⟩)] else [])
        (fun q₂ hq₂ rg2 hl2 hp2 hq2r hB2 => by
          have hh2 := prodHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have g6 : rg2.getD 6 0 = q₁ := (hp2 6 (by omega)).trans hq1r
          refine ⟨rg2, ?_, hl2, hp2, hq2r, hB2⟩
          simp only [hq₁, hq₂, and_self, ↓reduceDIte]
          refine reachesOut_emitFramedAndCode hc38 hB2 ?_ ?_
          · simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitQ,
              hh2.2.1, hh2.2.2.1, hh2.2.2.2.1, g6]
            rw [getElem?_pair_F1_struct P (FinFDFA.offInitQ_add_lt_structLen hq₁)]
            exact P.F₁.getElem?_structBits_initQ hq₁
          · simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg, eval_exprOffInitQ,
              hh2.2.1, hh2.2.2.2.2.1, hh2.2.2.2.2.2.1, hh2.2.2.2.2.2.2.1, hq2r]
            rw [getElem?_pair_F2_struct P
              (by rw [hα₂]; exact FinFDFA.offInitQ_add_lt_structLen hq₂)]
            simpa [hα₂] using P.F₂.getElem?_structBits_initQ hq₂)
      exact forCode_nest_step (by omega) hr2 hl2 hl1 hp2 hp1 hq1r hB2)
  exact ⟨r', hr', prodHdr_of_pres hhdr (by omega) hp' hB'⟩

/-- Stage 3 (`44..65`): emit framed `trQ`. -/
private theorem reachesOut_prod_trQ (isInter : Bool) (P : FinFDFAPair) {B : ℕ}
    (hB_sz : P.F₁.alpha ≤ B ∧ P.F₁.n ≤ B ∧ P.F₂.n ≤ B) {regs : List ℕ} (hhdr : ProdHdr P B regs) :
    ∃ regs', (prodWriter isInter).ReachesOut (encFinFDFAPair P)
        ((prodWriter isInter).Active B) (44, regs) (65, regs') (prodTrQOut P) ∧
      ProdHdr P B regs' := by
  have hc44 : (prodWriter isInter).CodeAt 44 (forCode 44 6 (reg 1) 47 65) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc47 : (prodWriter isInter).CodeAt 47 (forCode 47 7 (reg 4) 50 46) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc50 : (prodWriter isInter).CodeAt 50 (forCode 50 10 (reg 0) 53 49) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc53 : (prodWriter isInter).CodeAt 53 (forCode 53 11 (reg 1) 56 52) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc56 : (prodWriter isInter).CodeAt 56 (forCode 56 12 (reg 4) 59 55) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc59 : (prodWriter isInter).CodeAt 59 (emitFramedAndCode 59
      (exprF1Struct (add (exprOffTrQ (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (reg 6) (reg 0)) (reg 10)) (reg 1)) (reg 11))))
      (exprF2Struct (add (exprOffTrQ (reg 0) (reg 4) (reg 5))
        (add (mul (add (mul (reg 7) (reg 0)) (reg 10)) (reg 4)) (reg 12)))) 58) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hrlen : regs.length = 13 := hhdr.1
  have hα₂ : P.F₂.alpha = P.F₁.alpha := P.halpha.symm
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc44 hB_sz.2.1
    regs (by omega) hhdr.2.2.2.2.2.2.2 (fun rg _ hp => (hp 1 (by omega)).trans hhdr.2.2.1)
    (fun q₁ => (List.range P.F₂.n).flatMap fun q₂ => (List.range P.F₁.alpha).flatMap fun a =>
      (List.range P.F₁.n).flatMap fun x₁ => (List.range P.F₂.n).flatMap fun x₂ =>
        if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
          [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
            decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)] else [])
    (fun q₁ hq₁ rg1 hl1 hp1 hq1r hB1 => by
      have hh1 := prodHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc47
        hB_sz.2.2 rg1 (by omega) hB1
        (fun rg _ hp => (hp 4 (by omega)).trans hh1.2.2.2.2.2.1)
        (fun q₂ => (List.range P.F₁.alpha).flatMap fun a => (List.range P.F₁.n).flatMap fun x₁ =>
          (List.range P.F₂.n).flatMap fun x₂ =>
            if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
              [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
                decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)] else [])
        (fun q₂ hq₂ rg2 hl2 hp2 hq2r hB2 => by
          have hh2 := prodHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have q1_2 : rg2.getD 6 0 = q₁ := (hp2 6 (by omega)).trans hq1r
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc50
            hB_sz.1 rg2 (by omega) hB2
            (fun rg _ hp => (hp 0 (by omega)).trans hh2.2.1)
            (fun a => (List.range P.F₁.n).flatMap fun x₁ => (List.range P.F₂.n).flatMap fun x₂ =>
              if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
                [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
                  decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)] else [])
            (fun a ha rg3 hl3 hp3 har hB3 => by
              have hh3 := prodHdr_of_pres hh2 (by omega) (fun i hi => hp3 i (by omega)) hB3
              have q1_3 : rg3.getD 6 0 = q₁ := (hp3 6 (by omega)).trans q1_2
              have q2_3 : rg3.getD 7 0 = q₂ := (hp3 7 (by omega)).trans hq2r
              obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P)
                hc53 hB_sz.2.1 rg3 (by omega) hB3
                (fun rg _ hp => (hp 1 (by omega)).trans hh3.2.2.1)
                (fun x₁ => (List.range P.F₂.n).flatMap fun x₂ =>
                  if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
                    [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
                      decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)]
                  else [])
                (fun x₁ hx₁ rg4 hl4 hp4 hx1r hB4 => by
                  have hh4 := prodHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
                  have q1_4 : rg4.getD 6 0 = q₁ := (hp4 6 (by omega)).trans q1_3
                  have q2_4 : rg4.getD 7 0 = q₂ := (hp4 7 (by omega)).trans q2_3
                  have a_4 : rg4.getD 10 0 = a := (hp4 10 (by omega)).trans har
                  obtain ⟨rg5, hr5, hl5, hp5, hB5⟩ := reachesOut_forCode_pres
                    (w := encFinFDFAPair P) hc56 hB_sz.2.2 rg4 (by omega) hB4
                    (fun rg _ hp => (hp 4 (by omega)).trans hh4.2.2.2.2.2.1)
                    (fun x₂ => if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ a < P.F₁.alpha ∧
                        x₁ < P.F₁.n ∧ x₂ < P.F₂.n then
                      [true, decide (P.F₁.trQ ⟨q₁, h.1⟩ ⟨a, h.2.2.1⟩ = ⟨x₁, h.2.2.2.1⟩) &&
                        decide (P.F₂.trQ ⟨q₂, h.2.1⟩ ⟨a, P.halpha ▸ h.2.2.1⟩ = ⟨x₂, h.2.2.2.2⟩)]
                      else [])
                    (fun x₂ hx₂ rg5 hl5 hp5 hx2r hB5 => by
                      have hh5 := prodHdr_of_pres hh4 (by omega) (fun i hi => hp5 i (by omega)) hB5
                      have g6 : rg5.getD 6 0 = q₁ := (hp5 6 (by omega)).trans q1_4
                      have g7 : rg5.getD 7 0 = q₂ := (hp5 7 (by omega)).trans q2_4
                      have g10 : rg5.getD 10 0 = a := (hp5 10 (by omega)).trans a_4
                      have g11 : rg5.getD 11 0 = x₁ := (hp5 11 (by omega)).trans hx1r
                      refine ⟨rg5, ?_, hl5, hp5, hx2r, hB5⟩
                      simp only [hq₁, hq₂, ha, hx₁, hx₂, and_self, ↓reduceDIte]
                      refine reachesOut_emitFramedAndCode hc59 hB5 ?_ ?_
                      · simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg,
                          eval_exprOffTrQ, hh5.2.1, hh5.2.2.1, hh5.2.2.2.1, g6, g10, g11]
                        rw [getElem?_pair_F1_struct P
                          (FinFDFA.offTrQ_add_lt_structLen hq₁ ha hx₁)]
                        exact P.F₁.getElem?_structBits_trQ hq₁ ha hx₁
                      · simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg,
                          eval_exprOffTrQ, hh5.2.1, hh5.2.2.2.2.1, hh5.2.2.2.2.2.1,
                          hh5.2.2.2.2.2.2.1, g7, g10, hx2r]
                        rw [getElem?_pair_F2_struct P (by
                          rw [hα₂]; exact FinFDFA.offTrQ_add_lt_structLen hq₂ ha hx₂)]
                        simpa [hα₂] using
                          P.F₂.getElem?_structBits_trQ hq₂ (P.halpha ▸ ha) hx₂)
                  exact forCode_nest_step (by omega) hr5 hl5 hl4 hp5 hp4 hx1r hB5)
              exact forCode_nest_step (by omega) hr4 hl4 hl3 hp4 hp3 har hB4)
          exact forCode_nest_step (by omega) hr3 hl3 hl2 hp3 hp2 hq2r hB3)
      exact forCode_nest_step (by omega) hr2 hl2 hl1 hp2 hp1 hq1r hB2)
  exact ⟨r', hr', prodHdr_of_pres hhdr (by omega) hp' hB'⟩

/-- Stage 4 (`65..83`): emit framed `initP`. -/
private theorem reachesOut_prod_initP (isInter : Bool) (P : FinFDFAPair) {B : ℕ}
    (hB_sz : P.F₁.n ≤ B ∧ P.F₂.n ≤ B ∧ P.F₁.k ≤ B ∧ P.F₂.k ≤ B)
    {regs : List ℕ} (hhdr : ProdHdr P B regs) :
    ∃ regs', (prodWriter isInter).ReachesOut (encFinFDFAPair P)
        ((prodWriter isInter).Active B) (65, regs) (83, regs') (prodInitPOut P) ∧
      ProdHdr P B regs' := by
  have hc65 : (prodWriter isInter).CodeAt 65 (forCode 65 6 (reg 1) 68 83) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc68 : (prodWriter isInter).CodeAt 68 (forCode 68 7 (reg 4) 71 67) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc71 : (prodWriter isInter).CodeAt 71 (forCode 71 8 (reg 2) 74 70) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc74 : (prodWriter isInter).CodeAt 74 (forCode 74 9 (reg 5) 77 73) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc77 : (prodWriter isInter).CodeAt 77 (emitFramedAndCode 77
      (exprF1Struct (add (exprOffInitP (reg 0) (reg 1) (reg 2))
        (add (mul (reg 6) (reg 2)) (reg 8))))
      (exprF2Struct (add (exprOffInitP (reg 0) (reg 4) (reg 5))
        (add (mul (reg 7) (reg 5)) (reg 9)))) 76) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hrlen : regs.length = 13 := hhdr.1
  have hα₂ : P.F₂.alpha = P.F₁.alpha := P.halpha.symm
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc65 hB_sz.1
    regs (by omega) hhdr.2.2.2.2.2.2.2 (fun rg _ hp => (hp 1 (by omega)).trans hhdr.2.2.1)
    (fun q₁ => (List.range P.F₂.n).flatMap fun q₂ => (List.range P.F₁.k).flatMap fun p₁ =>
      (List.range P.F₂.k).flatMap fun p₂ =>
        if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
          [true, decide (P.F₁.initP ⟨q₁, h.1⟩ = ⟨p₁, h.2.2.1⟩) &&
            decide (P.F₂.initP ⟨q₂, h.2.1⟩ = ⟨p₂, h.2.2.2⟩)] else [])
    (fun q₁ hq₁ rg1 hl1 hp1 hq1r hB1 => by
      have hh1 := prodHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc68
        hB_sz.2.1 rg1 (by omega) hB1
        (fun rg _ hp => (hp 4 (by omega)).trans hh1.2.2.2.2.2.1)
        (fun q₂ => (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
          if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
            [true, decide (P.F₁.initP ⟨q₁, h.1⟩ = ⟨p₁, h.2.2.1⟩) &&
              decide (P.F₂.initP ⟨q₂, h.2.1⟩ = ⟨p₂, h.2.2.2⟩)] else [])
        (fun q₂ hq₂ rg2 hl2 hp2 hq2r hB2 => by
          have hh2 := prodHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have q1_2 : rg2.getD 6 0 = q₁ := (hp2 6 (by omega)).trans hq1r
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc71
            hB_sz.2.2.1 rg2 (by omega) hB2
            (fun rg _ hp => (hp 2 (by omega)).trans hh2.2.2.2.1)
            (fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
              if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
                [true, decide (P.F₁.initP ⟨q₁, h.1⟩ = ⟨p₁, h.2.2.1⟩) &&
                  decide (P.F₂.initP ⟨q₂, h.2.1⟩ = ⟨p₂, h.2.2.2⟩)] else [])
            (fun p₁ hp₁ rg3 hl3 hp3 hp1r hB3 => by
              obtain ⟨hh3, q1_3, q2_3⟩ :=
                prodHdr_preserve_q12 hh2 (by omega) hp3 q1_2 hq2r hB3
              obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P)
                hc74 hB_sz.2.2.2 rg3 (by omega) hB3
                (fun rg _ hp => (hp 5 (by omega)).trans hh3.2.2.2.2.2.2.1)
                (fun p₂ => if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
                  [true, decide (P.F₁.initP ⟨q₁, h.1⟩ = ⟨p₁, h.2.2.1⟩) &&
                    decide (P.F₂.initP ⟨q₂, h.2.1⟩ = ⟨p₂, h.2.2.2⟩)] else [])
                (fun p₂ hp₂ rg4 hl4 hp4 hp2r hB4 => by
                  have hh4 := prodHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
                  have g6 : rg4.getD 6 0 = q₁ := (hp4 6 (by omega)).trans q1_3
                  have g7 : rg4.getD 7 0 = q₂ := (hp4 7 (by omega)).trans q2_3
                  have g8 : rg4.getD 8 0 = p₁ := (hp4 8 (by omega)).trans hp1r
                  refine ⟨rg4, ?_, hl4, hp4, hp2r, hB4⟩
                  simp only [hq₁, hq₂, hp₁, hp₂, and_self, ↓reduceDIte]
                  refine reachesOut_emitFramedAndCode hc77 hB4 ?_ ?_
                  · simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg,
                      eval_exprOffInitP, hh4.2.1, hh4.2.2.1, hh4.2.2.2.1, g6, g8]
                    rw [getElem?_pair_F1_struct P (FinFDFA.offInitP_add_lt_structLen hq₁ hp₁)]
                    exact P.F₁.getElem?_structBits_initP hq₁ hp₁
                  · simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg,
                      eval_exprOffInitP, hh4.2.1, hh4.2.2.2.2.1, hh4.2.2.2.2.2.1,
                      hh4.2.2.2.2.2.2.1, g7, hp2r]
                    rw [getElem?_pair_F2_struct P (by
                      rw [hα₂]; exact FinFDFA.offInitP_add_lt_structLen hq₂ hp₂)]
                    simpa [hα₂] using P.F₂.getElem?_structBits_initP hq₂ hp₂)
              exact forCode_nest_step (by omega) hr4 hl4 hl3 hp4 hp3 hp1r hB4)
          exact forCode_nest_step (by omega) hr3 hl3 hl2 hp3 hp2 hq2r hB3)
      exact forCode_nest_step (by omega) hr2 hl2 hl1 hp2 hp1 hq1r hB2)
  exact ⟨r', hr', prodHdr_of_pres hhdr (by omega) hp' hB'⟩

/-- Stage 5 (`83..110`): emit framed `trP`. -/
private theorem reachesOut_prod_trP (isInter : Bool) (P : FinFDFAPair) {B : ℕ}
    (hB_sz : P.F₁.alpha ≤ B ∧ P.F₁.n ≤ B ∧ P.F₂.n ≤ B ∧ P.F₁.k ≤ B ∧ P.F₂.k ≤ B)
    {regs : List ℕ} (hhdr : ProdHdr P B regs) :
    ∃ regs', (prodWriter isInter).ReachesOut (encFinFDFAPair P)
        ((prodWriter isInter).Active B) (83, regs) (110, regs') (prodTrPOut P) ∧
      ProdHdr P B regs' := by
  have hc83 : (prodWriter isInter).CodeAt 83 (forCode 83 6 (reg 1) 86 110) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc86 : (prodWriter isInter).CodeAt 86 (forCode 86 7 (reg 4) 89 85) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc89 : (prodWriter isInter).CodeAt 89 (forCode 89 8 (reg 2) 92 88) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc92 : (prodWriter isInter).CodeAt 92 (forCode 92 9 (reg 5) 95 91) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc95 : (prodWriter isInter).CodeAt 95 (forCode 95 10 (reg 0) 98 94) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc98 : (prodWriter isInter).CodeAt 98 (forCode 98 11 (reg 2) 101 97) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc101 : (prodWriter isInter).CodeAt 101 (forCode 101 12 (reg 5) 104 100) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc104 : (prodWriter isInter).CodeAt 104 (emitFramedAndCode 104
      (exprF1Struct (add (exprOffTrP (reg 0) (reg 1) (reg 2))
        (add (mul (add (mul (add (mul (reg 6) (reg 2)) (reg 8)) (reg 0)) (reg 10)) (reg 2))
          (reg 11))))
      (exprF2Struct (add (exprOffTrP (reg 0) (reg 4) (reg 5))
        (add (mul (add (mul (add (mul (reg 7) (reg 5)) (reg 9)) (reg 0)) (reg 10)) (reg 5))
          (reg 12)))) 103) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hrlen : regs.length = 13 := hhdr.1
  have hα₂ : P.F₂.alpha = P.F₁.alpha := P.halpha.symm
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc83 hB_sz.2.1
    regs (by omega) hhdr.2.2.2.2.2.2.2 (fun rg _ hp => (hp 1 (by omega)).trans hhdr.2.2.1)
    (fun q₁ => (List.range P.F₂.n).flatMap fun q₂ => (List.range P.F₁.k).flatMap fun p₁ =>
      (List.range P.F₂.k).flatMap fun p₂ => (List.range P.F₁.alpha).flatMap fun a =>
        (List.range P.F₁.k).flatMap fun x₁ => (List.range P.F₂.k).flatMap fun x₂ =>
          if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
              a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
            [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                ⟨x₁, h.2.2.2.2.2.1⟩) &&
              decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩ ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ =
                ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
    (fun q₁ hq₁ rg1 hl1 hp1 hq1r hB1 => by
      have hh1 := prodHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc86
        hB_sz.2.2.1 rg1 (by omega) hB1 (fun rg _ hp => (hp 4 (by omega)).trans hh1.2.2.2.2.2.1)
        (fun q₂ => (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
          (List.range P.F₁.alpha).flatMap fun a => (List.range P.F₁.k).flatMap fun x₁ =>
            (List.range P.F₂.k).flatMap fun x₂ =>
              if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
                  a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                    ⟨x₁, h.2.2.2.2.2.1⟩) &&
                  decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩ ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ =
                    ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
        (fun q₂ hq₂ rg2 hl2 hp2 hq2r hB2 => by
          have hh2 := prodHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have q1_2 : rg2.getD 6 0 = q₁ := (hp2 6 (by omega)).trans hq1r
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc89
            hB_sz.2.2.2.1 rg2 (by omega) hB2 (fun rg _ hp => (hp 2 (by omega)).trans hh2.2.2.2.1)
            (fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
              (List.range P.F₁.alpha).flatMap fun a =>
              (List.range P.F₁.k).flatMap fun x₁ => (List.range P.F₂.k).flatMap fun x₂ =>
                if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
                    a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                  [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                      ⟨x₁, h.2.2.2.2.2.1⟩) &&
                    decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩ ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ =
                      ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
            (fun p₁ hp₁ rg3 hl3 hp3 hp1r hB3 => by
              obtain ⟨hh3, q1_3, q2_3⟩ :=
                prodHdr_preserve_q12 hh2 (by omega) hp3 q1_2 hq2r hB3
              obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P)
                hc92 hB_sz.2.2.2.2 rg3 (by omega) hB3
                (fun rg _ hp => (hp 5 (by omega)).trans hh3.2.2.2.2.2.2.1)
                (fun p₂ => (List.range P.F₁.alpha).flatMap fun a =>
                  (List.range P.F₁.k).flatMap fun x₁ => (List.range P.F₂.k).flatMap fun x₂ =>
                    if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
                        a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                      [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                          ⟨x₁, h.2.2.2.2.2.1⟩) &&
                        decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩ ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ =
                          ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
                (fun p₂ hp₂ rg4 hl4 hp4 hp2r hB4 => by
                  have hh4 := prodHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
                  have q1_4 : rg4.getD 6 0 = q₁ := (hp4 6 (by omega)).trans q1_3
                  have q2_4 : rg4.getD 7 0 = q₂ := (hp4 7 (by omega)).trans q2_3
                  have p1_4 : rg4.getD 8 0 = p₁ := (hp4 8 (by omega)).trans hp1r
                  obtain ⟨rg5, hr5, hl5, hp5, hB5⟩ := reachesOut_forCode_pres
                    (w := encFinFDFAPair P) hc95 hB_sz.1 rg4 (by omega) hB4
                    (fun rg _ hp => (hp 0 (by omega)).trans hh4.2.1)
                    (fun a => (List.range P.F₁.k).flatMap fun x₁ =>
                      (List.range P.F₂.k).flatMap fun x₂ =>
                        if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
                            a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                          [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                              ⟨x₁, h.2.2.2.2.2.1⟩) &&
                            decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩
                              ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ = ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
                    (fun a ha rg5 hl5 hp5 har hB5 => by
                      have hh5 := prodHdr_of_pres hh4 (by omega) (fun i hi => hp5 i (by omega)) hB5
                      have q1_5 : rg5.getD 6 0 = q₁ := (hp5 6 (by omega)).trans q1_4
                      have q2_5 : rg5.getD 7 0 = q₂ := (hp5 7 (by omega)).trans q2_4
                      have p1_5 : rg5.getD 8 0 = p₁ := (hp5 8 (by omega)).trans p1_4
                      have p2_5 : rg5.getD 9 0 = p₂ := (hp5 9 (by omega)).trans hp2r
                      obtain ⟨rg6, hr6, hl6, hp6, hB6⟩ := reachesOut_forCode_pres
                        (w := encFinFDFAPair P) hc98 hB_sz.2.2.2.1 rg5 (by omega) hB5
                        (fun rg _ hp => (hp 2 (by omega)).trans hh5.2.2.2.1)
                        (fun x₁ => (List.range P.F₂.k).flatMap fun x₂ =>
                          if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k ∧
                              a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                            [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                                ⟨x₁, h.2.2.2.2.2.1⟩) &&
                              decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩
                                ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ = ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
                        (fun x₁ hx₁ rg6 hl6 hp6 hx1r hB6 => by
                          have hh6 := prodHdr_of_pres hh5 (by omega)
                            (fun i hi => hp6 i (by omega)) hB6
                          have q1_6 : rg6.getD 6 0 = q₁ := (hp6 6 (by omega)).trans q1_5
                          have q2_6 : rg6.getD 7 0 = q₂ := (hp6 7 (by omega)).trans q2_5
                          have p1_6 : rg6.getD 8 0 = p₁ := (hp6 8 (by omega)).trans p1_5
                          have p2_6 : rg6.getD 9 0 = p₂ := (hp6 9 (by omega)).trans p2_5
                          have a_6 : rg6.getD 10 0 = a := (hp6 10 (by omega)).trans har
                          obtain ⟨rg7, hr7, hl7, hp7, hB7⟩ := reachesOut_forCode_pres
                            (w := encFinFDFAPair P) hc101 hB_sz.2.2.2.2 rg6 (by omega) hB6
                            (fun rg _ hp => (hp 5 (by omega)).trans hh6.2.2.2.2.2.2.1)
                            (fun x₂ => if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧
                                p₂ < P.F₂.k ∧ a < P.F₁.alpha ∧ x₁ < P.F₁.k ∧ x₂ < P.F₂.k then
                              [true, decide (P.F₁.trP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ⟨a, h.2.2.2.2.1⟩ =
                                  ⟨x₁, h.2.2.2.2.2.1⟩) &&
                                decide (P.F₂.trP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2.1⟩
                                  ⟨a, P.halpha ▸ h.2.2.2.2.1⟩ = ⟨x₂, h.2.2.2.2.2.2⟩)] else [])
                            (fun x₂ hx₂ rg7 hl7 hp7 hx2r hB7 => by
                              have hh7 := prodHdr_of_pres hh6 (by omega)
                                (fun i hi => hp7 i (by omega)) hB7
                              have g6 : rg7.getD 6 0 = q₁ := (hp7 6 (by omega)).trans q1_6
                              have g7 : rg7.getD 7 0 = q₂ := (hp7 7 (by omega)).trans q2_6
                              have g8 : rg7.getD 8 0 = p₁ := (hp7 8 (by omega)).trans p1_6
                              have g9 : rg7.getD 9 0 = p₂ := (hp7 9 (by omega)).trans p2_6
                              have g10 : rg7.getD 10 0 = a := (hp7 10 (by omega)).trans a_6
                              have g11 : rg7.getD 11 0 = x₁ := (hp7 11 (by omega)).trans hx1r
                              refine ⟨rg7, ?_, hl7, hp7, hx2r, hB7⟩
                              simp only [hq₁, hq₂, hp₁, hp₂, ha, hx₁, hx₂, and_self, ↓reduceDIte]
                              refine reachesOut_emitFramedAndCode hc104 hB7 ?_ ?_
                              · simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg,
                                  eval_exprOffTrP, hh7.2.1, hh7.2.2.1, hh7.2.2.2.1, g6, g8, g10,
                                  g11]
                                rw [getElem?_pair_F1_struct P
                                  (FinFDFA.offTrP_add_lt_structLen hq₁ hp₁ ha hx₁)]
                                exact P.F₁.getElem?_structBits_trP hq₁ hp₁ ha hx₁
                              · simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg,
                                  eval_exprOffTrP, hh7.2.1, hh7.2.2.2.2.1, hh7.2.2.2.2.2.1,
                                  hh7.2.2.2.2.2.2.1, g7, g9, g10, hx2r]
                                rw [getElem?_pair_F2_struct P (by
                                  rw [hα₂]; exact FinFDFA.offTrP_add_lt_structLen hq₂ hp₂ ha hx₂)]
                                simpa [hα₂] using
                                  P.F₂.getElem?_structBits_trP hq₂ hp₂ (P.halpha ▸ ha) hx₂)
                          exact forCode_nest_step (by omega) hr7 hl7 hl6 hp7 hp6 hx1r hB7)
                      exact forCode_nest_step (by omega) hr6 hl6 hl5 hp6 hp5 har hB6)
                  exact forCode_nest_step (by omega) hr5 hl5 hl4 hp5 hp4 hp2r hB5)
              exact forCode_nest_step (by omega) hr4 hl4 hl3 hp4 hp3 hp1r hB4)
          exact forCode_nest_step (by omega) hr3 hl3 hl2 hp3 hp2 hq2r hB3)
      exact forCode_nest_step (by omega) hr2 hl2 hl1 hp2 hp1 hq1r hB2)
  exact ⟨r', hr', prodHdr_of_pres hhdr (by omega) hp' hB'⟩

/-- Stage 6 (`111..127`): emit raw `accP`. -/
private theorem reachesOut_prod_accP (isInter : Bool) (P : FinFDFAPair) {B : ℕ}
    (hB_sz : P.F₁.n ≤ B ∧ P.F₂.n ≤ B ∧ P.F₁.k ≤ B ∧ P.F₂.k ≤ B)
    {regs : List ℕ} (hhdr : ProdHdr P B regs) :
    ∃ regs', (prodWriter isInter).ReachesOut (encFinFDFAPair P)
        ((prodWriter isInter).Active B) (111, regs) (127, regs') (prodAccPOut isInter P) ∧
      ProdHdr P B regs' := by
  have hc111 : (prodWriter isInter).CodeAt 111 (forCode 111 6 (reg 1) 114 127) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc114 : (prodWriter isInter).CodeAt 114 (forCode 114 7 (reg 4) 117 113) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc117 : (prodWriter isInter).CodeAt 117 (forCode 117 8 (reg 2) 120 116) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc120 : (prodWriter isInter).CodeAt 120 (forCode 120 9 (reg 5) 123 119) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hc123 : (prodWriter isInter).CodeAt 123 (emitRawOpCode isInter 123
      (exprF1Acc (add (mul (reg 6) (reg 2)) (reg 8)))
      (exprF2Acc (add (mul (reg 7) (reg 5)) (reg 9))) 122) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  have hα₂ : P.F₂.alpha = P.F₁.alpha := P.halpha.symm
  have hrlen : regs.length = 13 := hhdr.1
  obtain ⟨r', hr', hl', hp', hB'⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc111 hB_sz.1
    regs (by omega) hhdr.2.2.2.2.2.2.2 (fun rg _ hp => (hp 1 (by omega)).trans hhdr.2.2.1)
    (fun q₁ => (List.range P.F₂.n).flatMap fun q₂ => (List.range P.F₁.k).flatMap fun p₁ =>
      (List.range P.F₂.k).flatMap fun p₂ =>
        if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
          [if isInter then P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ && P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩
           else P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ || P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩] else [])
    (fun q₁ hq₁ rg1 hl1 hp1 hq1r hB1 => by
      have hh1 := prodHdr_of_pres hhdr (by omega) hp1 hB1
      obtain ⟨rg2, hr2, hl2, hp2, hB2⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc114
        hB_sz.2.1 rg1 (by omega) hB1
        (fun rg _ hp => (hp 4 (by omega)).trans hh1.2.2.2.2.2.1)
        (fun q₂ => (List.range P.F₁.k).flatMap fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
          if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
            [if isInter then
                P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ && P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩
             else
                P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ || P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩] else [])
        (fun q₂ hq₂ rg2 hl2 hp2 hq2r hB2 => by
          have hh2 := prodHdr_of_pres hh1 (by omega) (fun i hi => hp2 i (by omega)) hB2
          have q1_2 : rg2.getD 6 0 = q₁ := (hp2 6 (by omega)).trans hq1r
          obtain ⟨rg3, hr3, hl3, hp3, hB3⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P) hc117
            hB_sz.2.2.1 rg2 (by omega) hB2 (fun rg _ hp => (hp 2 (by omega)).trans hh2.2.2.2.1)
            (fun p₁ => (List.range P.F₂.k).flatMap fun p₂ =>
              if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
                [if isInter then P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ &&
                    P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩
                 else P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ||
                    P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩] else [])
            (fun p₁ hp₁ rg3 hl3 hp3 hp1r hB3 => by
              obtain ⟨hh3, q1_3, q2_3⟩ :=
                prodHdr_preserve_q12 hh2 (by omega) hp3 q1_2 hq2r hB3
              obtain ⟨rg4, hr4, hl4, hp4, hB4⟩ := reachesOut_forCode_pres (w := encFinFDFAPair P)
                hc120 hB_sz.2.2.2 rg3 (by omega) hB3
                (fun rg _ hp => (hp 5 (by omega)).trans hh3.2.2.2.2.2.2.1)
                (fun p₂ => if h : q₁ < P.F₁.n ∧ q₂ < P.F₂.n ∧ p₁ < P.F₁.k ∧ p₂ < P.F₂.k then
                  [if isInter then P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ &&
                      P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩
                   else P.F₁.accP ⟨q₁, h.1⟩ ⟨p₁, h.2.2.1⟩ ||
                      P.F₂.accP ⟨q₂, h.2.1⟩ ⟨p₂, h.2.2.2⟩] else [])
                (fun p₂ hp₂ rg4 hl4 hp4 hp2r hB4 => by
                  have hh4 := prodHdr_of_pres hh3 (by omega) (fun i hi => hp4 i (by omega)) hB4
                  have g6 : rg4.getD 6 0 = q₁ := (hp4 6 (by omega)).trans q1_3
                  have g7 : rg4.getD 7 0 = q₂ := (hp4 7 (by omega)).trans q2_3
                  have g8 : rg4.getD 8 0 = p₁ := (hp4 8 (by omega)).trans hp1r
                  refine ⟨rg4, ?_, hl4, hp4, hp2r, hB4⟩
                  simp only [hq₁, hq₂, hp₁, hp₂, and_self, ↓reduceDIte]
                  refine reachesOut_emitRawOpCode hc123 hB4 ?_ ?_
                  · simp only [exprF1Acc, eval_add, eval_mul, eval_const, eval_exprStructLen,
                      eval_reg, hh4.2.1, hh4.2.2.1, hh4.2.2.2.1, g6, g8]
                    exact getElem?_pair_F1_acc P hq₁ hp₁
                  · simp only [exprF2Acc, eval_add, eval_mul, eval_const, eval_exprStructLen,
                      eval_reg, hh4.2.1, hh4.2.2.2.2.1, hh4.2.2.2.2.2.1, hh4.2.2.2.2.2.2.1,
                      g7, hp2r]
                    simpa [hα₂] using getElem?_pair_F2_acc P hq₂ hp₂)
              exact forCode_nest_step (by omega) hr4 hl4 hl3 hp4 hp3 hp1r hB4)
          exact forCode_nest_step (by omega) hr3 hl3 hl2 hp3 hp2 hq2r hB3)
      exact forCode_nest_step (by omega) hr2 hl2 hl1 hp2 hp1 hq1r hB2)
  exact ⟨r', hr', prodHdr_of_pres hhdr (by omega) hp' hB'⟩

private theorem computableInLogSpace_prod (isInter : Bool) :
    ComputableInLogSpace (FinFDFAPair.prod isInter) encFinFDFAPair encFinFDFA := by
  refine (prodWriter isInter).computableInLogSpace_of_reachesOut 2 fun P => ?_
  set w := encFinFDFAPair P
  set B := (w.length + 1) ^ 2
  set α := P.F₁.alpha
  set n₁ := P.F₁.n
  set k₁ := P.F₁.k
  set n₂ := P.F₂.n
  set k₂ := P.F₂.k
  set off₂ := 2 * FinFDFA.encLen α n₁ k₁ + 1
  have hα₂ : P.F₂.alpha = α := P.halpha.symm
  have hwlen : w.length = 2 * FinFDFA.encLen α n₁ k₁ + 1 + FinFDFA.encLen α n₂ k₂ := by
    simp only [w, encFinFDFAPair_apply, List.length_append, length_frame, FinFDFA.length_encode,
      hα₂, α, n₁, k₁, n₂, k₂]
  have hα_le : α ≤ w.length := by
    have : α ≤ FinFDFA.encLen α n₁ k₁ := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  have hn₁_le : n₁ ≤ w.length := by
    have : n₁ ≤ FinFDFA.encLen α n₁ k₁ := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  have hk₁_le : k₁ ≤ w.length := by
    have : k₁ ≤ FinFDFA.encLen α n₁ k₁ := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  have hn₂_le : n₂ ≤ w.length := by
    have : n₂ ≤ FinFDFA.encLen α n₂ k₂ := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  have hk₂_le : k₂ ≤ w.length := by
    have : k₂ ≤ FinFDFA.encLen α n₂ k₂ := by
      simp only [FinFDFA.encLen_eq_closed, FinFDFA.structLen_eq_closed]; omega
    omega
  have hL_le_B : w.length ≤ B := by
    have : w.length + 1 ≤ (w.length + 1) ^ 2 := by nlinarith
    omega
  have hsq : w.length * w.length ≤ (w.length + 1) ^ 2 := by nlinarith
  have hn12_le_B : n₁ * n₂ ≤ B := (Nat.mul_le_mul hn₁_le hn₂_le).trans hsq
  have hk12_le_B : k₁ * k₂ ≤ B := (Nat.mul_le_mul hk₁_le hk₂_le).trans hsq
  have hB_hdr : ∀ {a0 a1 a2 a3 a4 a5 : ℕ}, a0 ≤ B → a1 ≤ B → a2 ≤ B → a3 ≤ B → a4 ≤ B → a5 ≤ B →
      ∀ r ∈ [a0, a1, a2, a3, a4, a5, 0, 0, 0, 0, 0, 0, 0], r ≤ B := by
    intro a0 a1 a2 a3 a4 a5 h0 h1 h2 h3 h4 h5 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  have h01 : (prodWriter isInter).ReachesOut w ((prodWriter isInter).Active B)
      (prodWriter isInter).init (11, [α, n₁, k₁, off₂, n₂, k₂, 0, 0, 0, 0, 0, 0, 0]) [] := by
    have hα_s := reachesOut_count (P := prodWriter isInter) (w := w) (B := B) (c := 0) (u := 0)
      (exit := 2) (n := α) (fun j => [j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (by cases isInter <;> rfl) (by cases isInter <;> rfl) (fun _ _ => by simp)
      (fun j hj => hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
        rw [getElem?_pair_F1_struct P (by simp only [FinFDFA.structLen_eq_closed]; omega),
          P.F₁.getElem?_structBits_alpha (le_of_lt hj)]
        simp [hj, α])
      (by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero]
        rw [getElem?_pair_F1_struct P (by
          simp only [FinFDFA.structLen_eq_closed]; omega), P.F₁.getElem?_structBits_alpha le_rfl]
        simp) 0 (Nat.zero_le _)
    have hn1_s := reachesOut_count (P := prodWriter isInter) (w := w) (B := B) (c := 2) (u := 1)
      (exit := 4) (n := n₁) (fun j => [α, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (by cases isInter <;> rfl) (by cases isInter <;> rfl) (fun _ _ => by simp)
      (fun j hj => hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F1_struct P (by
          simp only [FinFDFA.structLen_eq_closed]; omega), P.F₁.getElem?_structBits_n (le_of_lt hj)]
        simp [hj, n₁])
      (by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F1_struct P (by
          simp only [FinFDFA.structLen_eq_closed]; omega), P.F₁.getElem?_structBits_n le_rfl]
        simp) 0 (Nat.zero_le _)
    have hk1_s := reachesOut_count (P := prodWriter isInter) (w := w) (B := B) (c := 4) (u := 2)
      (exit := 6) (n := k₁) (fun j => [α, n₁, j, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (by cases isInter <;> rfl) (by cases isInter <;> rfl) (fun _ _ => by simp)
      (fun j hj => hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F1_struct P (by
          simp only [FinFDFA.structLen_eq_closed]; omega), P.F₁.getElem?_structBits_k (le_of_lt hj)]
        simp [hj, k₁])
      (by
        simp only [exprF1Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F1_struct P (by
          simp only [FinFDFA.structLen_eq_closed]; omega), P.F₁.getElem?_structBits_k le_rfl]
        simp) 0 (Nat.zero_le _)
    have hoff_s : (prodWriter isInter).ReachesOut w ((prodWriter isInter).Active B)
        (6, [α, n₁, k₁, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
        (7, [α, n₁, k₁, off₂, 0, 0, 0, 0, 0, 0, 0, 0, 0]) [] := by
      refine ReachesOut.assign
        (show (prodWriter isInter).instr 6 = _ by cases isInter <;> rfl)
        (hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
      simp only [eval_add, eval_mul, eval_const, eval_exprEncLen, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ, List.set_cons_succ, List.set_cons_zero]
      exact .refl _
    have hn2_s := reachesOut_count (P := prodWriter isInter) (w := w) (B := B) (c := 7) (u := 4)
      (exit := 9) (n := n₂) (fun j => [α, n₁, k₁, off₂, j, 0, 0, 0, 0, 0, 0, 0, 0])
      (by cases isInter <;> rfl) (by cases isInter <;> rfl) (fun _ _ => by simp)
      (fun j hj => hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F2_struct P (by
          simp only [FinFDFA.structLen_eq_closed, hα₂]; omega)]
        rw [← hα₂, P.F₂.getElem?_structBits_n (le_of_lt hj)]
        simp [hj, n₂])
      (by
        simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F2_struct P (by
          simp only [FinFDFA.structLen_eq_closed, hα₂]; omega)]
        rw [← hα₂, show n₂ = P.F₂.n from rfl, P.F₂.getElem?_structBits_n le_rfl]
        simp) 0 (Nat.zero_le _)
    have hk2_s := reachesOut_count (P := prodWriter isInter) (w := w) (B := B) (c := 9) (u := 5)
      (exit := 11) (n := k₂) (fun j => [α, n₁, k₁, off₂, n₂, j, 0, 0, 0, 0, 0, 0, 0])
      (by cases isInter <;> rfl) (by cases isInter <;> rfl) (fun _ _ => by simp)
      (fun j hj => hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun j hj => by
        simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F2_struct P (by
          simp only [FinFDFA.structLen_eq_closed, hα₂]; omega)]
        rw [← hα₂, show n₂ = P.F₂.n from rfl, P.F₂.getElem?_structBits_k (le_of_lt hj)]
        simp [hj, k₂])
      (by
        simp only [exprF2Struct, eval_add, eval_mul, eval_const, eval_reg, List.getD_cons_zero,
          List.getD_cons_succ]
        rw [getElem?_pair_F2_struct P (by
          simp only [FinFDFA.structLen_eq_closed, hα₂]; omega)]
        rw [← hα₂, show n₂ = P.F₂.n from rfl, show k₂ = P.F₂.k from rfl,
          P.F₂.getElem?_structBits_k le_rfl]
        simp) 0 (Nat.zero_le _)
    exact (hα_s.trans (hn1_s.trans (hk1_s.trans (hoff_s.trans (hn2_s.trans hk2_s))))).of_eq rfl
  let r0 : List ℕ := [α, n₁, k₁, off₂, n₂, k₂, 0, 0, 0, 0, 0, 0, 0]
  have hr0 : r0.length = 13 := rfl
  have hh0 : ProdHdr P B r0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hB_hdr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have hc11 : (prodWriter isInter).CodeAt 11 (emitFramedUnaryCode 11 6 (reg 0)) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r1, hr1, hl1, hp1, hB1⟩ := reachesOut_emitFramedUnaryCode (w := w) hc11 (by omega) r0
    (by omega) hh0.2.2.2.2.2.2.2 (fun rg _ hp => (hp 0 (by omega)).trans hh0.2.1)
  have hh1 := prodHdr_of_pres hh0 (by omega) hp1 hB1
  have hc18 : (prodWriter isInter).CodeAt 18 (emitFramedUnaryCode 18 6 (mul (reg 1) (reg 4))) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r2, hr2, hl2, hp2, hB2⟩ := reachesOut_emitFramedUnaryCode (w := w) hc18 hn12_le_B r1
    (by omega) hB1 (fun rg _ hp => by
      simp only [eval_mul, eval_reg, (hp 1 (by omega)).trans hh1.2.2.1,
        (hp 4 (by omega)).trans hh1.2.2.2.2.2.1]; rfl)
  have hh2 := prodHdr_of_pres hh1 (by omega) hp2 hB2
  have hc25 : (prodWriter isInter).CodeAt 25 (emitFramedUnaryCode 25 6 (mul (reg 2) (reg 5))) :=
    by cases isInter <;> exact codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨r3, hr3, hl3, hp3, hB3⟩ := reachesOut_emitFramedUnaryCode (w := w) hc25 hk12_le_B r2
    (by omega) hB2 (fun rg _ hp => by
      simp only [eval_mul, eval_reg, (hp 2 (by omega)).trans hh2.2.2.2.1,
        (hp 5 (by omega)).trans hh2.2.2.2.2.2.2.1]; rfl)
  have hh3 := prodHdr_of_pres hh2 (by omega) hp3 hB3
  obtain ⟨r4, hr4, hh4⟩ := reachesOut_prod_initQ isInter P ⟨by omega, by omega⟩ hh3
  obtain ⟨r5, hr5, hh5⟩ := reachesOut_prod_trQ isInter P ⟨by omega, by omega, by omega⟩ hh4
  obtain ⟨r6, hr6, hh6⟩ := reachesOut_prod_initP isInter P
    ⟨by omega, by omega, by omega, by omega⟩ hh5
  obtain ⟨r7, hr7, hh7⟩ := reachesOut_prod_trP isInter P
    ⟨by omega, by omega, by omega, by omega, by omega⟩ hh6
  have h110 : (prodWriter isInter).ReachesOut w ((prodWriter isInter).Active B)
      (110, r7) (111, r7) [false] :=
    ReachesOut.emit (show (prodWriter isInter).instr 110 = .emit false 111 by cases isInter <;> rfl)
      hh7.2.2.2.2.2.2.2 (.refl _)
  obtain ⟨r8, hr8, hh8⟩ := reachesOut_prod_accP isInter P
    ⟨by omega, by omega, by omega, by omega⟩ hh7
  have hchain := h01.trans (hr1.trans (hr2.trans (hr3.trans (hr4.trans
    (hr5.trans (hr6.trans (hr7.trans (h110.trans hr8))))))))
  refine ⟨(127, r8), _, [], hchain,
    by change (prodWriter isInter).instr 127 = .halt []; cases isInter <;> rfl, ?_,
    hh8.2.2.2.2.2.2.2⟩
  rw [encFinFDFA_apply, encode_prod_decomp]
  simp only [List.nil_append, List.append_nil, List.append_assoc, n₁, k₁, n₂, k₂]

/-- **Theorem 2 (logspace complexity of intersection, `main.tex:395-442`)**. -/
public theorem finFDFA_inter_logSpace :
    ComputableInLogSpace FinFDFAPair.inter encFinFDFAPair encFinFDFA :=
  computableInLogSpace_prod true

/-- **Theorem 2 (logspace complexity of union, `main.tex:395-442`)**. -/
public theorem finFDFA_union_logSpace :
    ComputableInLogSpace FinFDFAPair.union encFinFDFAPair encFinFDFA :=
  computableInLogSpace_prod false

end FinFDFAPair

end

end Papers.arxiv_1612_08154
