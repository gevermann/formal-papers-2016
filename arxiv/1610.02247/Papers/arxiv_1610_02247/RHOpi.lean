module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Stay, Lucius Gregory Meredith, "Logic
   as a distributive law", arXiv:1610.02247, https://arxiv.org/abs/1610.02247. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_1610_02247.ModalOperators

import Mathlib.Tactic.Basic

/-!
# Recursion, Greatest Fixed Points, and the Reflective Higher-Order π-Calculus (`Th(RHOpi)`)

This module formalizes Section 10 of Mike Stay and Lucius Gregory Meredith's "Logic as a
distributive law" (`arXiv:1610.02247`, `main.tex:553-631`):

- **Greatest fixed-point recursion (`main.tex:555-562`)**: greatest fixed points `OrderHom.gfp` on
  `Set T`, applied to liveness and firewall formulae.
- **Syntax and operational semantics of `Th(RHOpi)` (`main.tex:569-612`)**: mutually inductive
  names `RHOName X` (generating names, polyadic De Bruijn binders, quoted processes `⌜p⌝`),
  processes `RHOProc X` (`0`, `comm`, `|`, `send`, `recv`, `*x`), structural equivalence
  `StructEq` (commutative monoid laws `α, β, ι` and reflection `ε : *⌜p⌝ ≡ p`), and the
  communication rewrite `CHIStep` (`χ`, preserving the `comm` catalyst) plus consumable-catalyst
  comparison (`ConsumableCHIStep`, `main.tex:611`).
- **Non-determinism and non-confluence (`main.tex:605-609`)**:
  - Resource contention (`rhopi_comm_nondet_contention`, `main.tex:606`) and message-arrival-order
    nondeterminism (`rhopi_comm_nondet_msg_order`, `main.tex:608`).
  - `rhopi_not_deterministic` and `rhopi_not_confluent` (even modulo `StructEq`).
- **Replication encoding (`main.tex:613-615`)**: `rhopiD x`, `rhopiBang x P`, and the replication
  step theorem `rhopi_replication_step : CHIStep (par (rhopiBang x P) comm)
  (par (par (rhopiBang x P) P) comm)`.
- **Caires' rely-guarantee operator (`main.tex:617-618`)**: `cairesRelyGuarantee u v` as the exact
  specialization `contextModalPoint CHIStep .par u v`.
- **Namespaces (`main.tex:624-627`)**: `quotedNames_ssubset_allNames` showing `⌜⊤⌝ ⊂ ⊤` when
  `[Nonempty X]`.
- **Liveness (`main.tex:620-622`)**: proves both `structLivenessFormula_empty` (on finite syntax
  under structural decomposition alone, `recvDepth` strictly descends) and
  `behavLivenessFormula_nonempty` (under reduction-modulo liveness, a self-replicating reflective
  listener inhabits the greatest fixed point).
- **Firewall namespace logic (`main.tex:628-630`)**: `firewallFormula φ`, non-emptiness
  `firewallFormula_nonempty` (via `recv(⌜q⌝, 0)`), and static confinement
  `firewallFormula_confinement` (no process satisfying the firewall formula receives on any name in
  `⌜¬φ⌝`).
-/

public section

namespace Papers.arxiv_1610_02247

universe u

/-! ## Greatest Fixed-Point Recursion (`main.tex:555-562`) -/

private lemma gfp_set_unfold {T : Type u} (F : Set T →o Set T) : F.gfp = F F.gfp :=
  F.map_gfp.symm

private lemma subset_gfp_set {T : Type u} (F : Set T →o Set T) {S : Set T} (h : S ⊆ F S) :
    S ⊆ F.gfp :=
  F.le_gfp h

/-! ## Syntax of `Th(RHOpi)` (`main.tex:569-587`) -/

mutual
  /-- Sort `N` of RHOpi names (`main.tex:575, 585`) over a generating name type `X`:
  generators `gen x`, De Bruijn polyadic binder variables `bvar depth idx` (`idx`-th name received
  at binder depth `depth`), and quoted processes `quote p` (`⌜p⌝`). -/
  inductive RHOName (X : Type u) : Type u
    | gen : X → RHOName X
    | bvar : ℕ → ℕ → RHOName X
    | quote : RHOProc X → RHOName X

  /-- Sort `P` of RHOpi processes (`main.tex:576-586`):
  `0`, `comm`, parallel composition `p | q`, polyadic `send(x, ps)`, polyadic binder `recv(x, q)`,
  and dereference/evaluation `*x`. -/
  inductive RHOProc (X : Type u) : Type u
    | nil : RHOProc X
    | comm : RHOProc X
    | par : RHOProc X → RHOProc X → RHOProc X
    | send : RHOName X → RHOProcList X → RHOProc X
    | recv : RHOName X → RHOProc X → RHOProc X
    | eval : RHOName X → RHOProc X

  /-- Finite list of RHOpi processes (`P*`, `main.tex:580`). -/
  inductive RHOProcList (X : Type u) : Type u
    | nil : RHOProcList X
    | cons : RHOProc X → RHOProcList X → RHOProcList X
end

/-- Prepend a standard `List (RHOProc X)` onto a `RHOProcList X`. -/
def RHOProcList.prepend {X : Type u} : List (RHOProc X) → RHOProcList X → RHOProcList X
  | [], tail => tail
  | p :: ps, tail => .cons p (RHOProcList.prepend ps tail)

/-- Quote every process in a `RHOProcList X` to form the received name tuple `N*`. -/
def RHOProcList.quoteAll {X : Type u} : RHOProcList X → List (RHOName X)
  | .nil => []
  | .cons p ps => .quote p :: ps.quoteAll

/-! ## De Bruijn Shifting and Parallel Substitution -/

mutual
  /-- Shift bound variable depths `≥ cutoff` up by 1 in a `RHOName X`. -/
  def shiftName {X : Type u} (cutoff : ℕ) : RHOName X → RHOName X
    | .gen x => .gen x
    | .bvar d i => if cutoff ≤ d then .bvar (d + 1) i else .bvar d i
    | .quote p => .quote (shiftProc cutoff p)

  /-- Shift bound variable depths `≥ cutoff` up by 1 in a `RHOProc X`. -/
  def shiftProc {X : Type u} (cutoff : ℕ) : RHOProc X → RHOProc X
    | .nil => .nil
    | .comm => .comm
    | .par p q => .par (shiftProc cutoff p) (shiftProc cutoff q)
    | .send x ps => .send (shiftName cutoff x) (shiftProcList cutoff ps)
    | .recv x body => .recv (shiftName cutoff x) (shiftProc (cutoff + 1) body)
    | .eval x => .eval (shiftName cutoff x)

  /-- Shift bound variable depths `≥ cutoff` up by 1 in a `RHOProcList X`. -/
  def shiftProcList {X : Type u} (cutoff : ℕ) : RHOProcList X → RHOProcList X
    | .nil => .nil
    | .cons p ps => .cons (shiftProc cutoff p) (shiftProcList cutoff ps)
end

mutual
  /-- Substitute a polyadic name tuple `args` for binder depth `depth` in a `RHOName X`. -/
  def substName {X : Type u} (depth : ℕ) (args : List (RHOName X)) : RHOName X → RHOName X
    | .gen x => .gen x
    | .bvar d i =>
      if d = depth then
        Nat.iterate (shiftName 0) depth ((args[i]?).getD (.quote .nil))
      else if depth < d then
        .bvar (d - 1) i
      else
        .bvar d i
    | .quote p => .quote (substProc depth args p)

  /-- Substitute a polyadic name tuple `args` for binder depth `depth` in a `RHOProc X`. -/
  def substProc {X : Type u} (depth : ℕ) (args : List (RHOName X)) : RHOProc X → RHOProc X
    | .nil => .nil
    | .comm => .comm
    | .par p q => .par (substProc depth args p) (substProc depth args q)
    | .send x ps => .send (substName depth args x) (substProcList depth args ps)
    | .recv x body => .recv (substName depth args x) (substProc (depth + 1) args body)
    | .eval x => .eval (substName depth args x)

  /-- Substitute a polyadic name tuple `args` for binder depth `depth` in a `RHOProcList X`. -/
  def substProcList {X : Type u} (depth : ℕ) (args : List (RHOName X)) :
      RHOProcList X → RHOProcList X
    | .nil => .nil
    | .cons p ps => .cons (substProc depth args p) (substProcList depth args ps)
end

private lemma subst_shift_cancel {X : Type u} (args : List (RHOName X)) :
    (∀ (n : RHOName X) (d : ℕ), substName d args (shiftName d n) = n) ∧
    (∀ (p : RHOProc X) (d : ℕ), substProc d args (shiftProc d p) = p) ∧
    (∀ (ps : RHOProcList X) (d : ℕ), substProcList d args (shiftProcList d ps) = ps) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact @RHOName.rec X
      (motive_1 := fun n => ∀ d, substName d args (shiftName d n) = n)
      (motive_2 := fun p => ∀ d, substProc d args (shiftProc d p) = p)
      (motive_3 := fun ps => ∀ d, substProcList d args (shiftProcList d ps) = ps)
      (fun _ _ => rfl)
      (fun k i d => by
        dsimp only [shiftName]
        split_ifs with h
        · dsimp only [substName]
          have hne : k + 1 ≠ d := by omega
          have hgt : d < k + 1 := by omega
          simp only [hne, ↓reduceIte, hgt, Nat.add_sub_cancel]
        · dsimp only [substName]
          have hne : k ≠ d := by omega
          have hng : ¬ d < k := by omega
          simp only [hne, ↓reduceIte, hng])
      (fun _ ih d => congrArg RHOName.quote (ih d))
      (fun _ => rfl)
      (fun _ => rfl)
      (fun _ _ ih1 ih2 d => congrArg₂ RHOProc.par (ih1 d) (ih2 d))
      (fun _ _ ihn ihps d => congrArg₂ RHOProc.send (ihn d) (ihps d))
      (fun _ _ ihn ihb d => congrArg₂ RHOProc.recv (ihn d) (ihb (d + 1)))
      (fun _ ihn d => congrArg RHOProc.eval (ihn d))
      (fun _ => rfl)
      (fun _ _ ihp ihps d => congrArg₂ RHOProcList.cons (ihp d) (ihps d))
      n
  · intro p
    exact @RHOProc.rec X
      (motive_1 := fun n => ∀ d, substName d args (shiftName d n) = n)
      (motive_2 := fun p => ∀ d, substProc d args (shiftProc d p) = p)
      (motive_3 := fun ps => ∀ d, substProcList d args (shiftProcList d ps) = ps)
      (fun _ _ => rfl)
      (fun k i d => by
        dsimp only [shiftName]
        split_ifs with h
        · dsimp only [substName]
          have hne : k + 1 ≠ d := by omega
          have hgt : d < k + 1 := by omega
          simp only [hne, ↓reduceIte, hgt, Nat.add_sub_cancel]
        · dsimp only [substName]
          have hne : k ≠ d := by omega
          have hng : ¬ d < k := by omega
          simp only [hne, ↓reduceIte, hng])
      (fun _ ih d => congrArg RHOName.quote (ih d))
      (fun _ => rfl)
      (fun _ => rfl)
      (fun _ _ ih1 ih2 d => congrArg₂ RHOProc.par (ih1 d) (ih2 d))
      (fun _ _ ihn ihps d => congrArg₂ RHOProc.send (ihn d) (ihps d))
      (fun _ _ ihn ihb d => congrArg₂ RHOProc.recv (ihn d) (ihb (d + 1)))
      (fun _ ihn d => congrArg RHOProc.eval (ihn d))
      (fun _ => rfl)
      (fun _ _ ihp ihps d => congrArg₂ RHOProcList.cons (ihp d) (ihps d))
      p
  · intro ps
    exact @RHOProcList.rec X
      (motive_1 := fun n => ∀ d, substName d args (shiftName d n) = n)
      (motive_2 := fun p => ∀ d, substProc d args (shiftProc d p) = p)
      (motive_3 := fun ps => ∀ d, substProcList d args (shiftProcList d ps) = ps)
      (fun _ _ => rfl)
      (fun k i d => by
        dsimp only [shiftName]
        split_ifs with h
        · dsimp only [substName]
          have hne : k + 1 ≠ d := by omega
          have hgt : d < k + 1 := by omega
          simp only [hne, ↓reduceIte, hgt, Nat.add_sub_cancel]
        · dsimp only [substName]
          have hne : k ≠ d := by omega
          have hng : ¬ d < k := by omega
          simp only [hne, ↓reduceIte, hng])
      (fun _ ih d => congrArg RHOName.quote (ih d))
      (fun _ => rfl)
      (fun _ => rfl)
      (fun _ _ ih1 ih2 d => congrArg₂ RHOProc.par (ih1 d) (ih2 d))
      (fun _ _ ihn ihps d => congrArg₂ RHOProc.send (ihn d) (ihps d))
      (fun _ _ ihn ihb d => congrArg₂ RHOProc.recv (ihn d) (ihb (d + 1)))
      (fun _ ihn d => congrArg RHOProc.eval (ihn d))
      (fun _ => rfl)
      (fun _ _ ihp ihps d => congrArg₂ RHOProcList.cons (ihp d) (ihps d))
      ps

/-- Substituting at depth `d` after shifting at depth `d` cancels identically on names. -/
lemma substName_shiftName {X : Type u} (d : ℕ) (args : List (RHOName X)) (n : RHOName X) :
    substName d args (shiftName d n) = n :=
  (subst_shift_cancel args).1 n d

/-! ## Structural Equivalence `StructEq` and Communication Rewrites (`main.tex:589-612`) -/

/-- Structural equivalence `≡` on RHOpi processes (`main.tex:591-601`): commutative monoid laws
for `(|, 0)` (`α, β, ι`), reflection `*⌜p⌝ ≡ p` (`ε`), and congruence under `|`, `recv`, and
`send`. -/
inductive StructEq {X : Type u} : RHOProc X → RHOProc X → Prop
  | refl (p : RHOProc X) : StructEq p p
  | symm {p q : RHOProc X} : StructEq p q → StructEq q p
  | trans {p q r : RHOProc X} : StructEq p q → StructEq q r → StructEq p r
  | parAssoc (p₁ p₂ p₃ : RHOProc X) :
      StructEq (.par (.par p₁ p₂) p₃) (.par p₁ (.par p₂ p₃))
  | parComm (p₁ p₂ : RHOProc X) : StructEq (.par p₁ p₂) (.par p₂ p₁)
  | parZeroLeft (p : RHOProc X) : StructEq (.par .nil p) p
  | evalQuote (p : RHOProc X) : StructEq (.eval (.quote p)) p
  | parCong {p₁ q₁ p₂ q₂ : RHOProc X} :
      StructEq p₁ q₁ → StructEq p₂ q₂ → StructEq (.par p₁ p₂) (.par q₁ q₂)
  | recvCong (x : RHOName X) {b₁ b₂ : RHOProc X} :
      StructEq b₁ b₂ → StructEq (.recv x b₁) (.recv x b₂)
  | sendCong (x : RHOName X) (pre : List (RHOProc X)) {p q : RHOProc X} (post : RHOProcList X) :
      StructEq p q →
      StructEq (.send x (RHOProcList.prepend pre (.cons p post)))
        (.send x (RHOProcList.prepend pre (.cons q post)))

/-- Right unit law `p | 0 ≡ p` derived from `β` and `ι`. -/
lemma StructEq.parZeroRight {X : Type u} (p : RHOProc X) : StructEq (.par p .nil) p :=
  .trans (.parComm p .nil) (.parZeroLeft p)

/-- The single-step communication rewrite `χ` of `Th(RHOpi)` (`main.tex:594, 605-611`),
preserving the `comm` catalyst and closed under parallel composition and structural equivalence. -/
inductive CHIStep {X : Type u} : RHOProc X → RHOProc X → Prop
  | comm (x : RHOName X) (ps : RHOProcList X) (body : RHOProc X) :
      CHIStep (.par (.par (.send x ps) (.recv x body)) .comm)
        (.par (substProc 0 ps.quoteAll body) .comm)
  | parLeft {p p' : RHOProc X} (q : RHOProc X) :
      CHIStep p p' → CHIStep (.par p q) (.par p' q)
  | parRight (p : RHOProc X) {q q' : RHOProc X} :
      CHIStep q q' → CHIStep (.par p q) (.par p q')
  | struct {p p' q q' : RHOProc X} :
      StructEq p p' → CHIStep p' q' → StructEq q' q → CHIStep p q

/-- Alternative consumable-catalyst communication rewrite (`main.tex:611`), where `comm` tracks
compute ticks and is consumed on each communication step. -/
inductive ConsumableCHIStep {X : Type u} : RHOProc X → RHOProc X → Prop
  | comm (x : RHOName X) (ps : RHOProcList X) (body : RHOProc X) :
      ConsumableCHIStep (.par (.par (.send x ps) (.recv x body)) .comm)
        (substProc 0 ps.quoteAll body)
  | parLeft {p p' : RHOProc X} (q : RHOProc X) :
      ConsumableCHIStep p p' → ConsumableCHIStep (.par p q) (.par p' q)
  | parRight (p : RHOProc X) {q q' : RHOProc X} :
      ConsumableCHIStep q q' → ConsumableCHIStep (.par p q) (.par p q')
  | struct {p p' q q' : RHOProc X} :
      StructEq p p' → ConsumableCHIStep p' q' → StructEq q' q → ConsumableCHIStep p q

/-! ## `StructEq`-Invariant Observables -/

/-- Number of top-level `comm` catalyst processes (evaluating `*⌜p⌝` transparently). -/
def procCommCount {X : Type u} : RHOProc X → ℕ
  | .nil => 0
  | .comm => 1
  | .par p q => procCommCount p + procCommCount q
  | .send _ _ => 0
  | .recv _ _ => 0
  | .eval (.quote p) => procCommCount p
  | .eval (.gen _) => 0
  | .eval (.bvar _ _) => 0

/-- Number of top-level `send` processes on a given channel name `y`. -/
noncomputable def topSendCount {X : Type u} (y : RHOName X) : RHOProc X → ℕ
  | .nil => 0
  | .comm => 0
  | .par p q => topSendCount y p + topSendCount y q
  | .send x _ => by classical exact if x = y then 1 else 0
  | .recv _ _ => 0
  | .eval (.quote p) => topSendCount y p
  | .eval (.gen _) => 0
  | .eval (.bvar _ _) => 0

/-- Number of top-level `recv` processes on a given channel name `y`. -/
noncomputable def topRecvCount {X : Type u} (y : RHOName X) : RHOProc X → ℕ
  | .nil => 0
  | .comm => 0
  | .par p q => topRecvCount y p + topRecvCount y q
  | .send _ _ => 0
  | .recv x _ => by classical exact if x = y then 1 else 0
  | .eval (.quote p) => topRecvCount y p
  | .eval (.gen _) => 0
  | .eval (.bvar _ _) => 0

/-- Maximum nesting depth of `recv` binders reachable via `|` and `*⌜-⌝`. -/
def recvDepth {X : Type u} : RHOProc X → ℕ
  | .nil => 0
  | .comm => 0
  | .par p q => max (recvDepth p) (recvDepth q)
  | .send _ _ => 0
  | .recv _ body => recvDepth body + 1
  | .eval (.quote p) => recvDepth p
  | .eval (.gen _) => 0
  | .eval (.bvar _ _) => 0

/-- `procCommCount` is invariant under structural equivalence `StructEq`. -/
lemma procCommCount_of_structEq {X : Type u} {p q : RHOProc X} (h : StructEq p q) :
    procCommCount p = procCommCount q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | parAssoc p₁ p₂ p₃ => simp only [procCommCount, Nat.add_assoc]
  | parComm p₁ p₂ => simp only [procCommCount, Nat.add_comm]
  | parZeroLeft p => simp only [procCommCount, Nat.zero_add]
  | evalQuote p => rfl
  | parCong _ _ ih1 ih2 => simp only [procCommCount, ih1, ih2]
  | recvCong _ _ _ => rfl
  | sendCong _ _ _ _ _ => rfl

/-- `topSendCount y` is invariant under structural equivalence `StructEq`. -/
lemma topSendCount_of_structEq {X : Type u} (y : RHOName X) {p q : RHOProc X}
    (h : StructEq p q) : topSendCount y p = topSendCount y q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | parAssoc p₁ p₂ p₃ => simp only [topSendCount, Nat.add_assoc]
  | parComm p₁ p₂ => simp only [topSendCount, Nat.add_comm]
  | parZeroLeft p => simp only [topSendCount, Nat.zero_add]
  | evalQuote p => rfl
  | parCong _ _ ih1 ih2 => simp only [topSendCount, ih1, ih2]
  | recvCong _ _ _ => rfl
  | sendCong _ _ _ _ _ => rfl

/-- `topRecvCount y` is invariant under structural equivalence `StructEq`. -/
lemma topRecvCount_of_structEq {X : Type u} (y : RHOName X) {p q : RHOProc X}
    (h : StructEq p q) : topRecvCount y p = topRecvCount y q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | parAssoc p₁ p₂ p₃ => simp only [topRecvCount, Nat.add_assoc]
  | parComm p₁ p₂ => simp only [topRecvCount, Nat.add_comm]
  | parZeroLeft p => simp only [topRecvCount, Nat.zero_add]
  | evalQuote p => rfl
  | parCong _ _ ih1 ih2 => simp only [topRecvCount, ih1, ih2]
  | recvCong _ _ _ => rfl
  | sendCong _ _ _ _ _ => rfl

/-- `recvDepth` is invariant under structural equivalence `StructEq`. -/
lemma recvDepth_of_structEq {X : Type u} {p q : RHOProc X} (h : StructEq p q) :
    recvDepth p = recvDepth q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | parAssoc p₁ p₂ p₃ => simp only [recvDepth, Nat.max_assoc]
  | parComm p₁ p₂ => simp only [recvDepth, Nat.max_comm]
  | parZeroLeft p => simp only [recvDepth, Nat.zero_max]
  | evalQuote p => rfl
  | parCong _ _ ih1 ih2 => simp only [recvDepth, ih1, ih2]
  | recvCong _ _ ih => simp only [recvDepth, ih]
  | sendCong _ _ _ _ _ => rfl

/-- **Catalyst Preservation (`main.tex:611`)**: Every `CHIStep` preserves (never decreases) the
count of top-level `comm` catalysts. -/
theorem rhopi_comm_nondecreasing {X : Type u} {p q : RHOProc X} (h : CHIStep p q) :
    procCommCount p ≤ procCommCount q := by
  induction h with
  | comm x ps body =>
    simp only [procCommCount, Nat.zero_add]
    exact Nat.le_add_left 1 _
  | parLeft q _ ih =>
    simp only [procCommCount]
    exact Nat.add_le_add_right ih _
  | parRight p _ ih =>
    simp only [procCommCount]
    exact Nat.add_le_add_left ih _
  | struct hp _ hq ih =>
    rw [procCommCount_of_structEq hp, ← procCommCount_of_structEq hq]
    exact ih

/-- **Consumable Catalyst Contrast (`main.tex:611`)**: Under `ConsumableCHIStep`, a communication
step consumes a `comm` catalyst, strictly dropping `procCommCount` from `1` to `0`. -/
theorem rhopi_consumable_comm_decreases :
    ∃ (p q : RHOProc Unit), ConsumableCHIStep p q ∧
      procCommCount p = 1 ∧ procCommCount q = 0 :=
  ⟨.par (.par (.send (.gen ()) .nil) (.recv (.gen ()) .nil)) .comm, .nil,
    ConsumableCHIStep.comm (.gen ()) .nil .nil, rfl, rfl⟩

/-! ## Non-Determinism and Non-Confluence (`main.tex:605-609`) -/

/-- Any process capable of a `CHIStep` must have a matching top-level `send` and `recv` on some
common channel `z`. -/
lemma exists_matching_channel_of_chiStep {X : Type u} {p q : RHOProc X} (h : CHIStep p q) :
    ∃ z : RHOName X, 0 < topSendCount z p ∧ 0 < topRecvCount z p := by
  induction h with
  | comm x ps body =>
    refine ⟨x, ?_, ?_⟩
    · simp only [topSendCount, ↓reduceIte, Nat.add_zero, Nat.zero_lt_one]
    · simp only [topRecvCount, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.zero_lt_one]
  | parLeft q _ ih =>
    rcases ih with ⟨z, hs, hr⟩
    exact ⟨z, by simp only [topSendCount]; omega, by simp only [topRecvCount]; omega⟩
  | parRight p _ ih =>
    rcases ih with ⟨z, hs, hr⟩
    exact ⟨z, by simp only [topSendCount]; omega, by simp only [topRecvCount]; omega⟩
  | struct hp _ _ ih =>
    rcases ih with ⟨z, hs, hr⟩
    rw [← topSendCount_of_structEq z hp] at hs
    rw [← topRecvCount_of_structEq z hp] at hr
    exact ⟨z, hs, hr⟩

/-- **Resource Contention Nondeterminism (`main.tex:606`)**:
`recv(x, P) | recv(x, Q) | send(x, R) | comm` reduces in one `χ` step to both
`P(⌜R⌝) | recv(x, Q) | comm` and `recv(x, P) | Q(⌜R⌝) | comm`. -/
theorem rhopi_comm_nondet_contention {X : Type u} (x : RHOName X) (P Q R : RHOProc X) :
    let t : RHOProc X :=
      .par (.par (.par (.recv x P) (.recv x Q)) (.send x (.cons R .nil))) .comm
    CHIStep t (.par (.par (substProc 0 [.quote R] P) (.recv x Q)) .comm) ∧
    CHIStep t (.par (.par (.recv x P) (substProc 0 [.quote R] Q)) .comm) := by
  intro t
  constructor
  · have hstep : CHIStep (.par (.par (.send x (.cons R .nil)) (.recv x P)) .comm)
        (.par (substProc 0 [.quote R] P) .comm) :=
      CHIStep.comm x (.cons R .nil) P
    have hpar : CHIStep (.par (.par (.par (.send x (.cons R .nil)) (.recv x P)) .comm) (.recv x Q))
        (.par (.par (substProc 0 [.quote R] P) .comm) (.recv x Q)) :=
      CHIStep.parLeft (.recv x Q) hstep
    refine CHIStep.struct ?_ hpar ?_
    · exact StructEq.trans
        (StructEq.parCong
          (StructEq.trans
            (StructEq.parCong (StructEq.parComm (.recv x P) (.recv x Q)) (StructEq.refl _))
            (StructEq.trans
              (StructEq.parAssoc (.recv x Q) (.recv x P) (.send x (.cons R .nil)))
              (StructEq.parComm (.recv x Q) (.par (.recv x P) (.send x (.cons R .nil))))))
          (StructEq.refl .comm))
        (StructEq.trans
          (StructEq.parAssoc (.par (.recv x P) (.send x (.cons R .nil))) (.recv x Q) .comm)
          (StructEq.trans
            (StructEq.parCong (StructEq.parComm (.recv x P) (.send x (.cons R .nil)))
              (StructEq.parComm (.recv x Q) .comm))
            (StructEq.symm
              (StructEq.parAssoc (.par (.send x (.cons R .nil)) (.recv x P)) .comm (.recv x Q)))))
    · exact StructEq.trans
        (StructEq.parAssoc (substProc 0 [.quote R] P) .comm (.recv x Q))
        (StructEq.trans
          (StructEq.parCong (StructEq.refl _) (StructEq.parComm .comm (.recv x Q)))
          (StructEq.symm (StructEq.parAssoc (substProc 0 [.quote R] P) (.recv x Q) .comm)))
  · have hstep : CHIStep (.par (.par (.send x (.cons R .nil)) (.recv x Q)) .comm)
        (.par (substProc 0 [.quote R] Q) .comm) :=
      CHIStep.comm x (.cons R .nil) Q
    have hpar : CHIStep (.par (.recv x P) (.par (.par (.send x (.cons R .nil)) (.recv x Q)) .comm))
        (.par (.recv x P) (.par (substProc 0 [.quote R] Q) .comm)) :=
      CHIStep.parRight (.recv x P) hstep
    refine CHIStep.struct ?_ hpar ?_
    · exact StructEq.trans
        (StructEq.parCong
          (StructEq.parAssoc (.recv x P) (.recv x Q) (.send x (.cons R .nil)))
          (StructEq.refl .comm))
        (StructEq.trans
          (StructEq.parAssoc (.recv x P) (.par (.recv x Q) (.send x (.cons R .nil))) .comm)
          (StructEq.parCong (StructEq.refl _)
            (StructEq.parCong (StructEq.parComm (.recv x Q) (.send x (.cons R .nil)))
              (StructEq.refl .comm))))
    · exact StructEq.symm (StructEq.parAssoc (.recv x P) (substProc 0 [.quote R] Q) .comm)

/-- **Message Arrival Order Nondeterminism (`main.tex:608-609`)**:
`send(x, P) | send(x, Q) | recv(x, R) | comm` reduces in one `χ` step to both
`R(⌜P⌝) | send(x, Q) | comm` and `send(x, P) | R(⌜Q⌝) | comm`. -/
theorem rhopi_comm_nondet_msg_order {X : Type u} (x : RHOName X) (P Q R : RHOProc X) :
    let t : RHOProc X :=
      .par (.par (.par (.send x (.cons P .nil)) (.send x (.cons Q .nil))) (.recv x R)) .comm
    CHIStep t (.par (.par (substProc 0 [.quote P] R) (.send x (.cons Q .nil))) .comm) ∧
    CHIStep t (.par (.par (.send x (.cons P .nil)) (substProc 0 [.quote Q] R)) .comm) := by
  intro t
  constructor
  · have hstep : CHIStep (.par (.par (.send x (.cons P .nil)) (.recv x R)) .comm)
        (.par (substProc 0 [.quote P] R) .comm) :=
      CHIStep.comm x (.cons P .nil) R
    have hpar : CHIStep
        (.par (.par (.par (.send x (.cons P .nil)) (.recv x R)) .comm) (.send x (.cons Q .nil)))
        (.par (.par (substProc 0 [.quote P] R) .comm) (.send x (.cons Q .nil))) :=
      CHIStep.parLeft (.send x (.cons Q .nil)) hstep
    refine CHIStep.struct ?_ hpar ?_
    · exact StructEq.trans
        (StructEq.parCong
          (StructEq.trans
            (StructEq.parCong (StructEq.parComm (.send x (.cons P .nil)) (.send x (.cons Q .nil)))
              (StructEq.refl _))
            (StructEq.trans
              (StructEq.parAssoc (.send x (.cons Q .nil)) (.send x (.cons P .nil)) (.recv x R))
              (StructEq.parComm (.send x (.cons Q .nil))
                (.par (.send x (.cons P .nil)) (.recv x R)))))
          (StructEq.refl .comm))
        (StructEq.trans
          (StructEq.parAssoc (.par (.send x (.cons P .nil)) (.recv x R))
            (.send x (.cons Q .nil)) .comm)
          (StructEq.trans
            (StructEq.parCong (StructEq.refl _)
              (StructEq.parComm (.send x (.cons Q .nil)) .comm))
            (StructEq.symm
              (StructEq.parAssoc (.par (.send x (.cons P .nil)) (.recv x R)) .comm
                (.send x (.cons Q .nil))))))
    · exact StructEq.trans
        (StructEq.parAssoc (substProc 0 [.quote P] R) .comm (.send x (.cons Q .nil)))
        (StructEq.trans
          (StructEq.parCong (StructEq.refl _) (StructEq.parComm .comm (.send x (.cons Q .nil))))
          (StructEq.symm
            (StructEq.parAssoc (substProc 0 [.quote P] R) (.send x (.cons Q .nil)) .comm)))
  · have hstep : CHIStep (.par (.par (.send x (.cons Q .nil)) (.recv x R)) .comm)
        (.par (substProc 0 [.quote Q] R) .comm) :=
      CHIStep.comm x (.cons Q .nil) R
    have hpar : CHIStep
        (.par (.send x (.cons P .nil)) (.par (.par (.send x (.cons Q .nil)) (.recv x R)) .comm))
        (.par (.send x (.cons P .nil)) (.par (substProc 0 [.quote Q] R) .comm)) :=
      CHIStep.parRight (.send x (.cons P .nil)) hstep
    refine CHIStep.struct ?_ hpar ?_
    · exact StructEq.trans
        (StructEq.parCong
          (StructEq.parAssoc (.send x (.cons P .nil)) (.send x (.cons Q .nil)) (.recv x R))
          (StructEq.refl .comm))
        (StructEq.parAssoc (.send x (.cons P .nil))
          (.par (.send x (.cons Q .nil)) (.recv x R)) .comm)
    · exact StructEq.symm
        (StructEq.parAssoc (.send x (.cons P .nil)) (substProc 0 [.quote Q] R) .comm)

/-- **Non-Confluence and Non-Determinism of `Th(RHOpi)` (`main.tex:605-607`)**:
On `Fin 3`, the contention term `recv 0 (send 1 []) | recv 0 (send 2 []) | send 0 [] | comm`
reduces in one `CHIStep` to two normal forms `q₁` and `q₂` that admit no common reduct even modulo
structural equivalence `StructEq`. -/
theorem rhopi_not_confluent :
    ∃ (t q₁ q₂ : RHOProc (Fin 3)),
      CHIStep t q₁ ∧ CHIStep t q₂ ∧ ¬ StructEq q₁ q₂ ∧
      ¬ ∃ (w₁ w₂ : RHOProc (Fin 3)),
        Relation.ReflTransGen CHIStep q₁ w₁ ∧
        Relation.ReflTransGen CHIStep q₂ w₂ ∧
        StructEq w₁ w₂ := by
  let x : RHOName (Fin 3) := .gen 0
  let a : RHOName (Fin 3) := .gen 1
  let b : RHOName (Fin 3) := .gen 2
  let P : RHOProc (Fin 3) := .send a .nil
  let Q : RHOProc (Fin 3) := .send b .nil
  let t : RHOProc (Fin 3) :=
    .par (.par (.par (.recv x P) (.recv x Q)) (.send x (.cons .nil .nil))) .comm
  let q₁ : RHOProc (Fin 3) := .par (.par P (.recv x Q)) .comm
  let q₂ : RHOProc (Fin 3) := .par (.par (.recv x P) Q) .comm
  have hsteps := rhopi_comm_nondet_contention x P Q .nil
  have hq1_nf : ∀ r, ¬ CHIStep q₁ r := by
    intro r hr
    rcases exists_matching_channel_of_chiStep hr with ⟨z, hs, hr'⟩
    have hza : z = a := by
      simp only [q₁, P, topSendCount, Nat.add_zero] at hs
      split_ifs at hs with h
      · exact h.symm
      · exact absurd hs (by decide)
    have hzx : z = x := by
      simp only [q₁, P, topRecvCount, Nat.zero_add, Nat.add_zero] at hr'
      split_ifs at hr' with h
      · exact h.symm
      · exact absurd hr' (by decide)
    have hax : a = x := hza.symm.trans hzx
    exact absurd (RHOName.gen.inj hax) (by decide)
  have hq2_nf : ∀ r, ¬ CHIStep q₂ r := by
    intro r hr
    rcases exists_matching_channel_of_chiStep hr with ⟨z, hs, hr'⟩
    have hzb : z = b := by
      simp only [q₂, Q, topSendCount, Nat.zero_add, Nat.add_zero] at hs
      split_ifs at hs with h
      · exact h.symm
      · exact absurd hs (by decide)
    have hzx : z = x := by
      simp only [q₂, Q, topRecvCount, Nat.add_zero] at hr'
      split_ifs at hr' with h
      · exact h.symm
      · exact absurd hr' (by decide)
    have hbx : b = x := hzb.symm.trans hzx
    exact absurd (RHOName.gen.inj hbx) (by decide)
  have hne : ¬ StructEq q₁ q₂ := by
    intro h
    have hc := topSendCount_of_structEq a h
    have hba : b ≠ a := fun hb => absurd (RHOName.gen.inj hb) (by decide)
    simp only [q₁, q₂, P, Q, topSendCount, ↓reduceIte, hba, Nat.add_zero] at hc
    exact absurd hc (by decide)
  refine ⟨t, q₁, q₂, hsteps.1, hsteps.2, hne, ?_⟩
  rintro ⟨w₁, w₂, hw₁, hw₂, hstruct⟩
  have heq1 : w₁ = q₁ := by
    cases hw₁ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact absurd hstep (hq1_nf _)
  have heq2 : w₂ = q₂ := by
    cases hw₂ using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact absurd hstep (hq2_nf _)
  subst heq1; subst heq2
  exact hne hstruct

/-! ## Replication Encoding (`main.tex:613-615`) -/

/-- Auxiliary replicator `D(x) = recv(x, y ↦ send(x, *y) | *y)` (`main.tex:614`). -/
def rhopiD {X : Type u} (x : RHOName X) : RHOProc X :=
  .recv x (.par (.send (shiftName 0 x) (.cons (.eval (.bvar 0 0)) .nil)) (.eval (.bvar 0 0)))

/-- Replicated process `!P = send(x, D(x) | P) | D(x)` (`main.tex:615`). -/
def rhopiBang {X : Type u} (x : RHOName X) (P : RHOProc X) : RHOProc X :=
  .par (.send x (.cons (.par (rhopiD x) P) .nil)) (rhopiD x)

/-- **Replication Step Theorem (`main.tex:613-615`)**:
For any channel name `x` and process `P`, `(!P | comm)` reduces in a single `CHIStep` to
`((!P | P) | comm)`. -/
theorem rhopi_replication_step {X : Type u} (x : RHOName X) (P : RHOProc X) :
    CHIStep (.par (rhopiBang x P) .comm) (.par (.par (rhopiBang x P) P) .comm) := by
  let Q : RHOProc X := .par (rhopiD x) P
  let body : RHOProc X :=
    .par (.send (shiftName 0 x) (.cons (.eval (.bvar 0 0)) .nil)) (.eval (.bvar 0 0))
  have hcomm : CHIStep (.par (rhopiBang x P) .comm)
      (.par (substProc 0 [.quote Q] body) .comm) :=
    CHIStep.comm x (.cons Q .nil) body
  have hsub : substProc 0 [.quote Q] body =
      .par (.send x (.cons (.eval (.quote Q)) .nil)) (.eval (.quote Q)) := by
    simp only [body, substProc, substProcList, substName_shiftName, substName, ↓reduceIte,
      Function.iterate_zero, id_eq, List.getElem?_cons_zero, Option.getD_some]
  rw [hsub] at hcomm
  refine CHIStep.struct (StructEq.refl _) hcomm ?_
  refine StructEq.parCong ?_ (StructEq.refl .comm)
  have hsend : StructEq (.send x (.cons (.eval (.quote Q)) .nil)) (.send x (.cons Q .nil)) :=
    StructEq.sendCong x [] .nil (StructEq.evalQuote Q)
  have hpar1 : StructEq (.par (.send x (.cons (.eval (.quote Q)) .nil)) (.eval (.quote Q)))
      (.par (.send x (.cons Q .nil)) Q) :=
    StructEq.parCong hsend (StructEq.evalQuote Q)
  exact StructEq.trans hpar1
    (StructEq.symm (StructEq.parAssoc (.send x (.cons Q .nil)) (rhopiD x) P))

/-! ## Caires' Rely-Guarantee Modality (`main.tex:617-618`) -/

/-- Caires' rely-guarantee operator `u ▷ v = u ⟨- | -⟩ v` (`main.tex:617-618`) defined directly as
the specialization of the generic context modality `contextModalPoint`. -/
def cairesRelyGuarantee {X : Type u} (u v : RHOProc X) : Set (RHOProc X) :=
  contextModalPoint CHIStep RHOProc.par u v

/-- Membership characterization of `u ▷ v` (`main.tex:618`):
`t ∈ ⟦u ▷ v⟧ ↔ (t | u) ↠ v`. -/
theorem mem_cairesRelyGuarantee {X : Type u} {u v t : RHOProc X} :
    t ∈ cairesRelyGuarantee u v ↔ Relation.ReflTransGen CHIStep (.par t u) v :=
  mem_contextModalPoint

/-- Concrete witness: `!P` satisfies `comm ▷ ((!P | P) | comm)`. -/
theorem rhopiBang_mem_cairesRelyGuarantee {X : Type u} (x : RHOName X) (P : RHOProc X) :
    rhopiBang x P ∈ cairesRelyGuarantee .comm (.par (.par (rhopiBang x P) P) .comm) :=
  mem_cairesRelyGuarantee.mpr (Relation.ReflTransGen.single (rhopi_replication_step x P))

/-! ## Namespaces (`main.tex:624-627`) -/

/-- The top namespace `⊤` of all RHOpi names (`main.tex:626`). -/
def allNames (X : Type u) : Set (RHOName X) :=
  Set.univ

/-- The namespace `⌜⊤⌝` of names that are quoted processes (`main.tex:626`). -/
def quotedNames (X : Type u) : Set (RHOName X) :=
  Set.range RHOName.quote

/-- **Namespace Separation (`main.tex:626`)**: Whenever the set `X` of generating names is
nonempty, the set `⌜⊤⌝` of quoted processes is strictly smaller than the set `⊤` of all names. -/
theorem quotedNames_ssubset_allNames (X : Type u) [Nonempty X] :
    quotedNames X ⊂ allNames X := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro hsub
  rcases ‹Nonempty X› with ⟨x₀⟩
  have hmem : RHOName.gen x₀ ∈ quotedNames X := hsub (Set.mem_univ _)
  rcases hmem with ⟨p, hp⟩
  cases hp

/-! ## Liveness Formula (`main.tex:620-622`): Syntactic Empty vs. Behavioural Non-Empty -/

/-- Syntactic (structural-equivalence-only) liveness operator for `μ X. recv(⊤, x ↦ X) | ⊤`
(`main.tex:621`). -/
def structLivenessOp (X : Type u) : Set (RHOProc X) →o Set (RHOProc X) where
  toFun S :=
    { p | ∃ (n : RHOName X) (body rest : RHOProc X),
        StructEq p (.par (.recv n body) rest) ∧
        ∀ args : List (RHOName X), substProc 0 args body ∈ S }
  monotone' _ _ hsub _ hp := by
    rcases hp with ⟨n, body, rest, hstruct, hcont⟩
    exact ⟨n, body, rest, hstruct, fun args => hsub (hcont args)⟩

/-- Greatest fixed point of the syntactic liveness operator `structLivenessOp`. -/
def structLivenessFormula (X : Type u) : Set (RHOProc X) :=
  (structLivenessOp X).gfp

private lemma recvDepth_subst_nil_le {X : Type u} :
    (∀ (n : RHOName X) (d : ℕ),
      match substName d [] n with
      | .quote p => recvDepth p ≤ match n with | .quote q => recvDepth q | _ => 0
      | _ => True) ∧
    (∀ (p : RHOProc X) (d : ℕ), recvDepth (substProc d [] p) ≤ recvDepth p) ∧
    (∀ (_ps : RHOProcList X) (_d : ℕ), True) := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro n
    exact @RHOName.rec X
      (motive_1 := fun n => ∀ d,
        match substName d [] n with
        | .quote p => recvDepth p ≤ match n with | .quote q => recvDepth q | _ => 0
        | _ => True)
      (motive_2 := fun p => ∀ d, recvDepth (substProc d [] p) ≤ recvDepth p)
      (motive_3 := fun _ => ∀ _d : ℕ, True)
      (fun _ _ => trivial)
      (fun k i d => by
        dsimp only [substName]
        split_ifs with h1 h2
        · cases d with
          | zero => exact Nat.le_refl 0
          | succ m =>
            have hshift : ∀ (m : ℕ),
                Nat.iterate (shiftName (X := X) 0) m (.quote .nil) = .quote .nil := by
              intro m
              induction m with
              | zero => rfl
              | succ r ihr => rw [Function.iterate_succ_apply', ihr]; rfl
            rw [List.getElem?_nil, Option.getD_none, hshift (m + 1)]
            exact Nat.le_refl 0
        · trivial
        · trivial)
      (fun p ih d => ih d)
      (fun _ => Nat.le_refl 0)
      (fun _ => Nat.le_refl 0)
      (fun p q ih1 ih2 d => max_le_max (ih1 d) (ih2 d))
      (fun _ _ _ _ _ => Nat.le_refl 0)
      (fun _ _ _ ihb d => Nat.add_le_add_right (ihb (d + 1)) 1)
      (fun n ihn d => by
        have hn := ihn d
        dsimp only [substProc, recvDepth]
        cases hs : substName d [] n with
        | gen _ => exact Nat.zero_le _
        | bvar _ _ => exact Nat.zero_le _
        | quote p =>
          rw [hs] at hn
          cases n with
          | gen _ => exact hn
          | bvar _ _ => exact hn
          | quote q => exact hn)
      (fun _ => trivial)
      (fun _ _ _ _ _ => trivial)
      n
  · intro p
    exact @RHOProc.rec X
      (motive_1 := fun n => ∀ d,
        match substName d [] n with
        | .quote p => recvDepth p ≤ match n with | .quote q => recvDepth q | _ => 0
        | _ => True)
      (motive_2 := fun p => ∀ d, recvDepth (substProc d [] p) ≤ recvDepth p)
      (motive_3 := fun _ => ∀ _d : ℕ, True)
      (fun _ _ => trivial)
      (fun k i d => by
        dsimp only [substName]
        split_ifs with h1 h2
        · cases d with
          | zero => exact Nat.le_refl 0
          | succ m =>
            have hshift : ∀ (m : ℕ),
                Nat.iterate (shiftName (X := X) 0) m (.quote .nil) = .quote .nil := by
              intro m
              induction m with
              | zero => rfl
              | succ r ihr => rw [Function.iterate_succ_apply', ihr]; rfl
            rw [List.getElem?_nil, Option.getD_none, hshift (m + 1)]
            exact Nat.le_refl 0
        · trivial
        · trivial)
      (fun p ih d => ih d)
      (fun _ => Nat.le_refl 0)
      (fun _ => Nat.le_refl 0)
      (fun p q ih1 ih2 d => max_le_max (ih1 d) (ih2 d))
      (fun _ _ _ _ _ => Nat.le_refl 0)
      (fun _ _ _ ihb d => Nat.add_le_add_right (ihb (d + 1)) 1)
      (fun n ihn d => by
        have hn := ihn d
        dsimp only [substProc, recvDepth]
        cases hs : substName d [] n with
        | gen _ => exact Nat.zero_le _
        | bvar _ _ => exact Nat.zero_le _
        | quote p =>
          rw [hs] at hn
          cases n with
          | gen _ => exact hn
          | bvar _ _ => exact hn
          | quote q => exact hn)
      (fun _ => trivial)
      (fun _ _ _ _ _ => trivial)
      p

/-- **Formalization-Note Disproof (`main.tex:620-622`)**: On well-founded finite inductive
`RHOProc X`, structural decomposition without computational reduction yields an empty greatest
fixed point `structLivenessFormula X = ∅` because `recvDepth` strictly decreases on each unfolding.
-/
theorem structLivenessFormula_empty (X : Type u) : structLivenessFormula X = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  suffices ∀ (k : ℕ) (q : RHOProc X), recvDepth q = k → q ∉ structLivenessFormula X from
    this (recvDepth p) p rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hqk hmem
    rw [structLivenessFormula, gfp_set_unfold] at hmem
    rcases hmem with ⟨n, body, rest, hstruct, hcont⟩
    have hmem' : substProc 0 [] body ∈ structLivenessFormula X := hcont []
    have hlt : recvDepth (substProc 0 [] body) < k := by
      have h1 := recvDepth_subst_nil_le.2.1 body 0
      have h2 : recvDepth q = max (recvDepth body + 1) (recvDepth rest) :=
        recvDepth_of_structEq hstruct
      omega
    exact ih (recvDepth (substProc 0 [] body)) hlt (substProc 0 [] body) rfl hmem'

/-- Behavioural (reduction-modulo) liveness operator for `μ X. recv(⊤, x ↦ X) | ⊤`
(`main.tex:620-622`): `p` can reduce via `CHIStep` to a process factored as `recv(n, body) | rest`
whose continuation remains in `S` for all received message tuples. -/
def behavLivenessOp (X : Type u) : Set (RHOProc X) →o Set (RHOProc X) where
  toFun S :=
    { p | ∃ (n : RHOName X) (body rest : RHOProc X),
        Relation.ReflTransGen CHIStep p (.par (.recv n body) rest) ∧
        ∀ args : List (RHOName X), substProc 0 args body ∈ S }
  monotone' _ _ hsub _ hp := by
    rcases hp with ⟨n, body, rest, hred, hcont⟩
    exact ⟨n, body, rest, hred, fun args => hsub (hcont args)⟩

/-- Greatest fixed point of the behavioural liveness operator `behavLivenessOp`. -/
def behavLivenessFormula (X : Type u) : Set (RHOProc X) :=
  (behavLivenessOp X).gfp

/-- **Positive Liveness Realization (`main.tex:620-622`)**:
Under `behavLivenessFormula`, whenever `[Nonempty X]` (providing a channel name `z`), the
reflective self-replicating listener `Q = send(z, K) | K | comm` (with
`K = recv(z, y ↦ recv(z, _ ↦ send(z, *y) | *y | comm))`) unconditionally inhabits the greatest
fixed point `behavLivenessFormula X`. -/
theorem behavLivenessFormula_nonempty (X : Type u) [Nonempty X] :
    (behavLivenessFormula X).Nonempty := by
  rcases ‹Nonempty X› with ⟨z⟩
  let K : RHOProc X :=
    .recv (.gen z)
      (.recv (.gen z)
        (.par (.par (.send (.gen z) (.cons (.eval (.bvar 1 0)) .nil)) (.eval (.bvar 1 0))) .comm))
  let Q : RHOProc X := .par (.par (.send (.gen z) (.cons K .nil)) K) .comm
  have hshiftK : shiftName 0 (.quote K) = .quote K := rfl
  have hstep : CHIStep Q (.par (.recv (.gen z) Q) .comm) := by
    let bodyK : RHOProc X :=
      .recv (.gen z)
        (.par (.par (.send (.gen z) (.cons (.eval (.bvar 1 0)) .nil)) (.eval (.bvar 1 0))) .comm)
    have hc : CHIStep Q (.par (substProc 0 [.quote K] bodyK) .comm) :=
      CHIStep.comm (.gen z) (.cons K .nil) bodyK
    have hsub : substProc 0 [.quote K] bodyK =
        .recv (.gen z)
          (.par (.par (.send (.gen z) (.cons (.eval (.quote K)) .nil))
            (.eval (.quote K))) .comm) := by
      simp only [bodyK, substProc, substProcList, substName, ↓reduceIte, Nat.zero_add,
        Function.iterate_one, List.getElem?_cons_zero, Option.getD_some, hshiftK]
    rw [hsub] at hc
    refine CHIStep.struct (StructEq.refl Q) hc ?_
    refine StructEq.parCong (StructEq.recvCong (.gen z) ?_) (StructEq.refl .comm)
    exact StructEq.parCong
      (StructEq.parCong (StructEq.sendCong (.gen z) [] .nil (StructEq.evalQuote K))
        (StructEq.evalQuote K))
      (StructEq.refl .comm)
  have hclosedQ : ∀ args : List (RHOName X), substProc 0 args Q = Q := by
    intro args
    simp only [Q, K, substProc, substProcList, substName]
    have h10 : ¬ (1 : ℕ) = 2 := by decide
    have h21 : ¬ (2 : ℕ) < 1 := by decide
    simp only [h10, h21, ↓reduceIte]
  have hpost : ({Q} : Set (RHOProc X)) ⊆ behavLivenessOp X {Q} := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨.gen z, Q, .comm, Relation.ReflTransGen.single hstep, fun args => ?_⟩
    rw [hclosedQ args]
    exact Set.mem_singleton Q
  exact ⟨Q, subset_gfp_set (behavLivenessOp X) hpost (Set.mem_singleton Q)⟩

/-! ## Firewall Namespace Logic (`main.tex:628-630`) -/

private lemma exists_structEq_recv_of_topRecvCount_pos {X : Type u} (n : RHOName X) :
    ∀ (r : RHOProc X), 0 < topRecvCount n r →
      ∃ body rest : RHOProc X, StructEq r (.par (.recv n body) rest)
  | .nil, hpos => absurd hpos (Nat.not_lt_zero 0)
  | .comm, hpos => absurd hpos (Nat.not_lt_zero 0)
  | .send _ _, hpos => absurd hpos (Nat.not_lt_zero 0)
  | .recv m body, hpos => by
    simp only [topRecvCount] at hpos
    split_ifs at hpos with hmn
    · subst hmn
      exact ⟨body, .nil, StructEq.symm (StructEq.parZeroRight (.recv m body))⟩
    · exact absurd hpos (Nat.not_lt_zero 0)
  | .par p q, hpos => by
    simp only [topRecvCount] at hpos
    by_cases hp : 0 < topRecvCount n p
    · rcases exists_structEq_recv_of_topRecvCount_pos n p hp with ⟨body, rest, hstruct⟩
      refine ⟨body, .par rest q, ?_⟩
      exact StructEq.trans (StructEq.parCong hstruct (StructEq.refl q))
        (StructEq.parAssoc (.recv n body) rest q)
    · have hq : 0 < topRecvCount n q := by omega
      rcases exists_structEq_recv_of_topRecvCount_pos n q hq with ⟨body, rest, hstruct⟩
      refine ⟨body, .par rest p, ?_⟩
      exact StructEq.trans (StructEq.parComm p q)
        (StructEq.trans (StructEq.parCong hstruct (StructEq.refl p))
          (StructEq.parAssoc (.recv n body) rest p))
  | .eval (.gen _), hpos => absurd hpos (Nat.not_lt_zero 0)
  | .eval (.bvar _ _), hpos => absurd hpos (Nat.not_lt_zero 0)
  | .eval (.quote p), hpos => by
    rcases exists_structEq_recv_of_topRecvCount_pos n p hpos with ⟨body, rest, hstruct⟩
    exact ⟨body, rest, StructEq.trans (StructEq.evalQuote p) hstruct⟩

/-- Exact characterization of `0 < topRecvCount n r`: a process `r` has a top-level `recv` on `n`
iff `r` factors up to `StructEq` as `recv(n, body) | rest`. -/
lemma topRecvCount_pos_iff_exists_structEq_recv {X : Type u} (n : RHOName X) (r : RHOProc X) :
    0 < topRecvCount n r ↔ ∃ body rest : RHOProc X, StructEq r (.par (.recv n body) rest) := by
  constructor
  · exact exists_structEq_recv_of_topRecvCount_pos n r
  · rintro ⟨body, rest, hstruct⟩
    rw [topRecvCount_of_structEq n hstruct]
    simp only [topRecvCount, ↓reduceIte]
    omega

/-- The negative guard `¬recv(⌜¬φ⌝, ⊤)` (`main.tex:629`): processes containing no top-level
`recv` on any quoted process outside `φ`. -/
def noForbiddenRecv {X : Type u} (φ : Set (RHOProc X)) : Set (RHOProc X) :=
  { r | ∀ q' : RHOProc X, q' ∉ φ →
      ∀ body rest : RHOProc X, ¬ StructEq r (.par (.recv (.quote q') body) rest) }

/-- Monotone firewall operator for `main.tex:629`:
`μ X. recv(⌜φ⌝, x ↦ (X ∨ 0) | ¬recv(⌜¬φ⌝, ⊤)) | ¬recv(⌜¬φ⌝, ⊤)`. -/
def firewallOp {X : Type u} (φ : Set (RHOProc X)) : Set (RHOProc X) →o Set (RHOProc X) where
  toFun S :=
    { p | ∃ (q body rest : RHOProc X),
        q ∈ φ ∧
        StructEq p (.par (.recv (.quote q) body) rest) ∧
        rest ∈ noForbiddenRecv φ ∧
        ∀ args : List (RHOName X),
          ∃ c₁ c₂ : RHOProc X,
            StructEq (substProc 0 args body) (.par c₁ c₂) ∧
            (c₁ ∈ S ∨ StructEq c₁ .nil) ∧
            c₂ ∈ noForbiddenRecv φ }
  monotone' _ _ hsub _ hp := by
    rcases hp with ⟨q, body, rest, hq, hstruct, hrest, hcont⟩
    refine ⟨q, body, rest, hq, hstruct, hrest, fun args => ?_⟩
    rcases hcont args with ⟨c₁, c₂, hcs, hc₁, hc₂⟩
    exact ⟨c₁, c₂, hcs, hc₁.imp (fun h => hsub h) id, hc₂⟩

/-- The firewall formula (`main.tex:629`) defined as the greatest fixed point
`(firewallOp φ).gfp`. -/
def firewallFormula {X : Type u} (φ : Set (RHOProc X)) : Set (RHOProc X) :=
  (firewallOp φ).gfp

/-- Unfolding law for `firewallFormula φ`. -/
theorem firewallFormula_unfold {X : Type u} (φ : Set (RHOProc X)) :
    firewallFormula φ = firewallOp φ (firewallFormula φ) :=
  gfp_set_unfold (firewallOp φ)

/-- `0` satisfies `noForbiddenRecv φ` for every namespace predicate `φ`. -/
lemma nil_mem_noForbiddenRecv {X : Type u} (φ : Set (RHOProc X)) :
    (RHOProc.nil : RHOProc X) ∈ noForbiddenRecv φ := by
  intro q' _ body rest hstruct
  have hpos : 0 < topRecvCount (.quote q') (.nil : RHOProc X) :=
    (topRecvCount_pos_iff_exists_structEq_recv (.quote q') .nil).mpr ⟨body, rest, hstruct⟩
  exact Nat.not_lt_zero 0 hpos

/-- **Non-Vacuity of the Firewall Formula (`main.tex:629`)**:
Whenever the allowed namespace `φ` is nonempty (`q ∈ φ`), the process `recv(⌜q⌝, 0)` inhabits
`firewallFormula φ` (using the `X ∨ 0` clause in `main.tex:629`). -/
theorem firewallFormula_nonempty {X : Type u} {φ : Set (RHOProc X)} {q : RHOProc X} (hq : q ∈ φ) :
    RHOProc.recv (.quote q) .nil ∈ firewallFormula φ := by
  have hpost : ({RHOProc.recv (.quote q) .nil} : Set (RHOProc X)) ⊆
      firewallOp φ {RHOProc.recv (.quote q) .nil} := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨q, .nil, .nil, hq, StructEq.symm (StructEq.parZeroRight _),
      nil_mem_noForbiddenRecv φ, fun _ => ?_⟩
    exact ⟨.nil, .nil, StructEq.symm (StructEq.parZeroLeft .nil), Or.inr (StructEq.refl .nil),
      nil_mem_noForbiddenRecv φ⟩
  exact subset_gfp_set (firewallOp φ) hpost (Set.mem_singleton _)

/-- **Firewall Static Confinement Theorem (`main.tex:628-630`)**:
Any process `p` satisfying `firewallFormula φ` receives no messages on any forbidden quoted name
`⌜q'⌝` with `q' ∉ φ` (i.e., `p ∈ noForbiddenRecv φ`). -/
theorem firewallFormula_confinement {X : Type u} {φ : Set (RHOProc X)} {p : RHOProc X}
    (hp : p ∈ firewallFormula φ) : p ∈ noForbiddenRecv φ := by
  rw [firewallFormula_unfold] at hp
  rcases hp with ⟨q, body, rest, hq, hstruct, hrest, _⟩
  intro q' hq' body' rest' hforb
  have hpos : 0 < topRecvCount (.quote q') p :=
    (topRecvCount_pos_iff_exists_structEq_recv (.quote q') p).mpr ⟨body', rest', hforb⟩
  rw [topRecvCount_of_structEq (.quote q') hstruct] at hpos
  have hne : RHOName.quote q ≠ RHOName.quote q' := fun h => hq' (by cases h; exact hq)
  simp only [topRecvCount, hne, ↓reduceIte, Nat.zero_add] at hpos
  rcases (topRecvCount_pos_iff_exists_structEq_recv (.quote q') rest).mp hpos with ⟨b, r, hr⟩
  exact hrest q' hq' b r hr

end Papers.arxiv_1610_02247

end
