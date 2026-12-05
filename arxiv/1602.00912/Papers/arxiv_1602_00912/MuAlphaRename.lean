module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fareed Arif, "From $\mu$-Calculus to
   Alternating Tree Automata using Parity Games", arXiv:1602.00912,
   https://arxiv.org/abs/1602.00912. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1602_00912.MuPolyTimeReduction

/-!
# Position-Indexed Alpha-Renaming and Polish Enclosing-Binder Correspondence

Provides position-indexed $\alpha$-renaming (`alphaRename`) into `MuFormula.NormalForm` together
with semantic preservation (`eval_alphaRename`) and the exact correspondence between Polish
enclosing-binder lookup (`tokEnclosingBinder`) and preorder ancestor stacks (`ancsAt`).

## Main definitions

- `alphaRename`: position-indexed $\alpha$-renaming to normal form.
- `ancsAt`: enclosing binder stack at preorder position `i`.

## Main results

- `eval_alphaRename`: semantic preservation of `alphaRename`.
- `alphaRename_normalForm`: `alphaRename` produces a `MuFormula.NormalForm` formula.
- `tokEnclosingBinder_eq_lookupAnc`: Polish binder lookup equals ancestor-stack lookup.
-/

public section

namespace Papers.arxiv_1602_00912

/-! ### Part 1: Position-Indexed Alpha-Renaming to Normal Form -/

/-- Maximum atomic proposition or binder index occurring anywhere in `φ`. -/
@[expose] def maxProp : MuFormula ℕ → ℕ
  | .bot | .top => 0
  | .var p | .negVar p => p
  | .or a b | .and a b => max (maxProp a) (maxProp b)
  | .box a | .diamond a => maxProp a
  | .mu p a | .nu p a => max p (maxProp a)

private theorem freeVars_le_maxProp {φ : MuFormula ℕ} {p : ℕ} (hp : p ∈ φ.freeVars) :
    p ≤ maxProp φ := by
  induction φ with
  | bot | top => simp at hp
  | var q | negVar q =>
    simp only [MuFormula.freeVars_var, MuFormula.freeVars_negVar,
      Finset.mem_singleton] at hp; subst hp; exact le_rfl
  | or a b iha ihb | and a b iha ihb =>
    simp only [MuFormula.freeVars_or, MuFormula.freeVars_and, Finset.mem_union] at hp
    rcases hp with h | h
    · exact (iha h).trans (le_max_left _ _)
    · exact (ihb h).trans (le_max_right _ _)
  | box a iha | diamond a iha => exact iha hp
  | mu q a iha | nu q a iha =>
    simp only [MuFormula.freeVars_mu, MuFormula.freeVars_nu, Finset.mem_erase] at hp
    exact (iha hp.2).trans (le_max_right _ _)

/-- Lookup the innermost ancestor binding `p` from an outermost-to-innermost list `ancs` of
`(binderPos, originalVar)` pairs. -/
@[expose] def lookupAnc (ancs : List (ℕ × ℕ)) (p : ℕ) : Option ℕ :=
  (ancs.reverse.find? fun jp => decide (jp.2 = p)).map Prod.fst

theorem lookupAnc_eq_find (ancs : List (ℕ × ℕ)) (p : ℕ) :
    lookupAnc ancs p = (ancs.reverse.find? fun jp => decide (jp.2 = p)).map Prod.fst :=
  rfl

/-- Position-indexed $\alpha$-renaming replacing each fixpoint binder at preorder position `pos`
with fresh variable `base + pos`. -/
@[expose] def alphaRename (base : ℕ) : MuFormula ℕ → ℕ → List (ℕ × ℕ) → MuFormula ℕ
  | .bot, _, _ => .bot
  | .top, _, _ => .top
  | .var p, _, ancs =>
      match lookupAnc ancs p with
      | some j => .var (base + j)
      | none => .var p
  | .negVar p, _, _ => .negVar p
  | .or a b, pos, ancs =>
      .or (alphaRename base a (pos + 1) ancs) (alphaRename base b (pos + 1 + a.size) ancs)
  | .and a b, pos, ancs =>
      .and (alphaRename base a (pos + 1) ancs) (alphaRename base b (pos + 1 + a.size) ancs)
  | .box a, pos, ancs => .box (alphaRename base a (pos + 1) ancs)
  | .diamond a, pos, ancs => .diamond (alphaRename base a (pos + 1) ancs)
  | .mu p a, pos, ancs =>
      .mu (base + pos) (alphaRename base a (pos + 1) (ancs ++ [(pos, p)]))
  | .nu p a, pos, ancs =>
      .nu (base + pos) (alphaRename base a (pos + 1) (ancs ++ [(pos, p)]))

@[simp] theorem alphaRename_bot (base pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base .bot pos ancs = .bot := rfl
@[simp] theorem alphaRename_top (base pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base .top pos ancs = .top := rfl
@[simp] theorem alphaRename_var (base p pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.var p) pos ancs =
      match lookupAnc ancs p with | some j => .var (base + j) | none => .var p := rfl
@[simp] theorem alphaRename_negVar (base p pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.negVar p) pos ancs = .negVar p := rfl
@[simp] theorem alphaRename_or (base : ℕ) (a b : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.or a b) pos ancs =
      .or (alphaRename base a (pos + 1) ancs)
        (alphaRename base b (pos + 1 + a.size) ancs) := rfl
@[simp] theorem alphaRename_and (base : ℕ) (a b : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.and a b) pos ancs =
      .and (alphaRename base a (pos + 1) ancs)
        (alphaRename base b (pos + 1 + a.size) ancs) := rfl
@[simp] theorem alphaRename_box (base : ℕ) (a : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.box a) pos ancs = .box (alphaRename base a (pos + 1) ancs) := rfl
@[simp] theorem alphaRename_diamond (base : ℕ) (a : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.diamond a) pos ancs = .diamond (alphaRename base a (pos + 1) ancs) := rfl
@[simp] theorem alphaRename_mu (base p : ℕ) (a : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.mu p a) pos ancs =
      .mu (base + pos) (alphaRename base a (pos + 1) (ancs ++ [(pos, p)])) := rfl
@[simp] theorem alphaRename_nu (base p : ℕ) (a : MuFormula ℕ) (pos : ℕ) (ancs : List (ℕ × ℕ)) :
    alphaRename base (.nu p a) pos ancs =
      .nu (base + pos) (alphaRename base a (pos + 1) (ancs ++ [(pos, p)])) := rfl

theorem alphaRename_size (base : ℕ) (φ : MuFormula ℕ) (pos : ℕ)
    (ancs : List (ℕ × ℕ)) :
    (alphaRename base φ pos ancs).size = φ.size := by
  induction φ generalizing pos ancs with
  | bot | top | negVar _ => rfl
  | var p => simp only [alphaRename]; cases lookupAnc ancs p <;> rfl
  | or a b iha ihb | and a b iha ihb =>
    simp [iha, ihb]
  | box a ih | diamond a ih | mu _ a ih | nu _ a ih =>
    simp [ih]

theorem eval_alphaRename {S : Type*} (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)) (K K' : TransitionSystem ℕ S),
      maxProp φ < base →
      φ.WellFormed →
      (∀ jp ∈ ancs, jp.1 < pos) →
      (∀ jp ∈ ancs, MuFormula.PositiveIn jp.2 φ) →
      K'.rel = K.rel →
      (∀ p ∈ φ.freeVars,
        match lookupAnc ancs p with
        | some j => K'.propSet (base + j) = K.propSet p
        | none => K'.propSet p = K.propSet p) →
      MuFormula.eval K' (alphaRename base φ pos ancs) = MuFormula.eval K φ := by
  induction φ with
  | bot | top => intros; simp
  | var p =>
    intro pos ancs K K' _ _ _ _ _ hagree
    have h := hagree p (by simp)
    simp only [alphaRename]
    cases hlu : lookupAnc ancs p with
    | none => rw [hlu] at h; simpa using h
    | some j => rw [hlu] at h; simpa using h
  | negVar p =>
    intro pos ancs K K' _ _ _ hpos _ hagree
    have hnone : lookupAnc ancs p = none := by
      simp only [lookupAnc, Option.map_eq_none_iff, List.find?_eq_none, List.mem_reverse,
        decide_eq_true_eq]
      intro jp hjp heq
      exact hpos jp hjp heq.symm
    have h := hagree p (by simp)
    rw [hnone] at h
    simp only [alphaRename, MuFormula.eval_negVar, h]
  | or a b iha ihb =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.eval_or]
    rw [iha (pos + 1) ancs K K' (by omega) hwf.1 (fun jp hj => by have := hlt jp hj; omega)
        (fun jp hj => (hpos jp hj).1) hrel
        (fun p hp => hagree p (by simp [hp])),
      ihb (pos + 1 + a.size) ancs K K' (by omega) hwf.2 (fun jp hj => by have := hlt jp hj; omega)
        (fun jp hj => (hpos jp hj).2) hrel
        (fun p hp => hagree p (by simp [hp]))]
  | and a b iha ihb =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.eval_and]
    rw [iha (pos + 1) ancs K K' (by omega) hwf.1 (fun jp hj => by have := hlt jp hj; omega)
        (fun jp hj => (hpos jp hj).1) hrel
        (fun p hp => hagree p (by simp [hp])),
      ihb (pos + 1 + a.size) ancs K K' (by omega) hwf.2 (fun jp hj => by have := hlt jp hj; omega)
        (fun jp hj => (hpos jp hj).2) hrel
        (fun p hp => hagree p (by simp [hp]))]
  | box a ih =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    ext s
    simp only [alphaRename, MuFormula.mem_eval_box, hrel]
    rw [ih (pos + 1) ancs K K' hbase hwf (fun jp hj => by have := hlt jp hj; omega) hpos hrel
      hagree]
  | diamond a ih =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    ext s
    simp only [alphaRename, MuFormula.mem_eval_diamond, hrel]
    rw [ih (pos + 1) ancs K K' hbase hwf (fun jp hj => by have := hlt jp hj; omega) hpos hrel
      hagree]
  | mu p a ih =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.eval_mu]
    congr 1; ext S'
    simp only [Set.mem_ofPred_eq]
    have hbody : MuFormula.eval (K'.updateLabel (base + pos) S')
          (alphaRename base a (pos + 1) (ancs ++ [(pos, p)])) =
        MuFormula.eval (K.updateLabel p S') a := by
      refine ih (pos + 1) (ancs ++ [(pos, p)]) (K.updateLabel p S')
        (K'.updateLabel (base + pos) S') (by omega) hwf.2 ?_ ?_ (by simpa using hrel) ?_
      · intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · have := hlt jp h; omega
        · omega
      · intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · rcases hpos jp h with heq | hpa
          · subst heq; exact hwf.1
          · exact hpa
        · exact hwf.1
      · intro q hq
        by_cases hqp : q = p
        · subst hqp
          have hlu : lookupAnc (ancs ++ [(pos, q)]) q = some pos := by simp [lookupAnc_eq_find]
          rw [hlu]; simp
        · have hlu : lookupAnc (ancs ++ [(pos, p)]) q = lookupAnc ancs q := by
            simp [lookupAnc_eq_find, Ne.symm hqp]
          rw [hlu]
          have hqfree : q ∈ (MuFormula.mu p a).freeVars := by simp [hq, hqp]
          have ha := hagree q hqfree
          rw [TransitionSystem.propSet_updateLabel_ne _ hqp]
          cases hlu' : lookupAnc ancs q with
          | none =>
            rw [hlu'] at ha; dsimp only at ha ⊢
            have hqle := freeVars_le_maxProp hq
            rw [TransitionSystem.propSet_updateLabel_ne _ (by omega), ha]
          | some j =>
            rw [hlu'] at ha; dsimp only at ha ⊢
            have hjmem : ∃ r, (j, r) ∈ ancs := by
              simp only [lookupAnc, Option.map_eq_some_iff] at hlu'
              obtain ⟨jp, hfind, rfl⟩ := hlu'
              have hmem := List.mem_of_find?_eq_some hfind
              rw [List.mem_reverse] at hmem
              exact ⟨jp.2, hmem⟩
            obtain ⟨r, hr⟩ := hjmem
            have hjlt : j < pos := hlt (j, r) hr
            rw [TransitionSystem.propSet_updateLabel_ne _ (by omega), ha]
    rw [hbody]
  | nu p a ih =>
    intro pos ancs K K' hbase hwf hlt hpos hrel hagree
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.eval_nu]
    congr 1; ext S'
    simp only [Set.mem_ofPred_eq]
    have hbody : MuFormula.eval (K'.updateLabel (base + pos) S')
          (alphaRename base a (pos + 1) (ancs ++ [(pos, p)])) =
        MuFormula.eval (K.updateLabel p S') a := by
      refine ih (pos + 1) (ancs ++ [(pos, p)]) (K.updateLabel p S')
        (K'.updateLabel (base + pos) S') (by omega) hwf.2 ?_ ?_ (by simpa using hrel) ?_
      · intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · have := hlt jp h; omega
        · omega
      · intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · rcases hpos jp h with heq | hpa
          · subst heq; exact hwf.1
          · exact hpa
        · exact hwf.1
      · intro q hq
        by_cases hqp : q = p
        · subst hqp
          have hlu : lookupAnc (ancs ++ [(pos, q)]) q = some pos := by simp [lookupAnc_eq_find]
          rw [hlu]; simp
        · have hlu : lookupAnc (ancs ++ [(pos, p)]) q = lookupAnc ancs q := by
            simp [lookupAnc_eq_find, Ne.symm hqp]
          rw [hlu]
          have hqfree : q ∈ (MuFormula.nu p a).freeVars := by simp [hq, hqp]
          have ha := hagree q hqfree
          rw [TransitionSystem.propSet_updateLabel_ne _ hqp]
          cases hlu' : lookupAnc ancs q with
          | none =>
            rw [hlu'] at ha; dsimp only at ha ⊢
            have hqle := freeVars_le_maxProp hq
            rw [TransitionSystem.propSet_updateLabel_ne _ (by omega), ha]
          | some j =>
            rw [hlu'] at ha; dsimp only at ha ⊢
            have hjmem : ∃ r, (j, r) ∈ ancs := by
              simp only [lookupAnc, Option.map_eq_some_iff] at hlu'
              obtain ⟨jp, hfind, rfl⟩ := hlu'
              have hmem := List.mem_of_find?_eq_some hfind
              rw [List.mem_reverse] at hmem
              exact ⟨jp.2, hmem⟩
            obtain ⟨r, hr⟩ := hjmem
            have hjlt : j < pos := hlt (j, r) hr
            rw [TransitionSystem.propSet_updateLabel_ne _ (by omega), ha]
    rw [hbody]

theorem alphaRename_boundVars_range (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)) {q : ℕ},
      q ∈ (alphaRename base φ pos ancs).boundVars →
      base + pos ≤ q ∧ q < base + pos + φ.size := by
  induction φ with
  | bot | top | negVar _ =>
    intro _ _ _ hq; simp at hq
  | var p =>
    intro _ ancs _ hq
    simp only [alphaRename] at hq
    cases hlu : lookupAnc ancs p <;> simp [hlu] at hq
  | or a b iha ihb | and a b iha ihb =>
    intro pos ancs q hq
    simp only [alphaRename, MuFormula.boundVars_or, MuFormula.boundVars_and, Finset.mem_union] at hq
    simp only [MuFormula.size_or, MuFormula.size_and]
    rcases hq with h | h
    · have := iha (pos + 1) ancs h; omega
    · have := ihb (pos + 1 + a.size) ancs h; omega
  | box a ih | diamond a ih =>
    intro pos ancs q hq
    simp only [alphaRename, MuFormula.boundVars_box, MuFormula.boundVars_diamond] at hq
    have := ih (pos + 1) ancs hq
    simp only [MuFormula.size_box, MuFormula.size_diamond]; omega
  | mu p a ih | nu p a ih =>
    intro pos ancs q hq
    simp only [alphaRename, MuFormula.boundVars_mu, MuFormula.boundVars_nu, Finset.mem_insert] at hq
    simp only [MuFormula.size_mu, MuFormula.size_nu]
    rcases hq with rfl | h
    · have := a.size_pos; omega
    · have := ih (pos + 1) (ancs ++ [(pos, p)]) h; omega

private theorem alphaRename_freeVars_mem (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)) {q : ℕ},
      maxProp φ < base →
      q ∈ (alphaRename base φ pos ancs).freeVars →
      q < base ∨ ∃ jp ∈ ancs, q = base + jp.1 := by
  induction φ with
  | bot | top => intro _ _ _ _ hq; simp at hq
  | var p =>
    intro _ ancs q hbase hq
    simp only [maxProp] at hbase
    simp only [alphaRename] at hq
    cases hlu : lookupAnc ancs p with
    | none =>
      rw [hlu] at hq; simp only [MuFormula.freeVars_var, Finset.mem_singleton] at hq; left; omega
    | some j =>
      rw [hlu] at hq; simp only [MuFormula.freeVars_var, Finset.mem_singleton] at hq
      simp only [lookupAnc, Option.map_eq_some_iff] at hlu
      obtain ⟨jp, hfind, rfl⟩ := hlu
      have hmem := List.mem_of_find?_eq_some hfind
      rw [List.mem_reverse] at hmem
      exact Or.inr ⟨jp, hmem, hq⟩
  | negVar p =>
    intro _ _ q hbase hq
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.freeVars_negVar, Finset.mem_singleton] at hq; left; omega
  | or a b iha ihb | and a b iha ihb =>
    intro pos ancs q hbase hq
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.freeVars_or, MuFormula.freeVars_and, Finset.mem_union] at hq
    rcases hq with h | h
    · exact iha (pos + 1) ancs (by omega) h
    · exact ihb (pos + 1 + a.size) ancs (by omega) h
  | box a ih | diamond a ih =>
    intro pos ancs q hbase hq
    simp only [alphaRename, MuFormula.freeVars_box, MuFormula.freeVars_diamond] at hq
    exact ih (pos + 1) ancs hbase hq
  | mu p a ih | nu p a ih =>
    intro pos ancs q hbase hq
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.freeVars_mu, MuFormula.freeVars_nu, Finset.mem_erase] at hq
    rcases ih (pos + 1) (ancs ++ [(pos, p)]) (by omega) hq.2 with hlt | ⟨jp, hjp, hqeq⟩
    · exact Or.inl hlt
    · simp only [List.mem_append, List.mem_singleton] at hjp
      rcases hjp with hmem | rfl
      · exact Or.inr ⟨jp, hmem, hqeq⟩
      · exact absurd hqeq hq.1

private theorem alphaRename_positiveIn_ge (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)) (x : ℕ),
      maxProp φ < base → base ≤ x →
      MuFormula.PositiveIn x (alphaRename base φ pos ancs) := by
  induction φ with
  | bot | top => intros; trivial
  | var p =>
    intro _ ancs _ _ _; simp only [alphaRename]; cases lookupAnc ancs p <;> trivial
  | negVar p =>
    intro _ _ x hbase hx
    simp only [maxProp] at hbase
    simp only [alphaRename, MuFormula.positiveIn_negVar]; omega
  | or a b iha ihb | and a b iha ihb =>
    intro pos ancs x hbase hx
    simp only [maxProp] at hbase
    exact ⟨iha (pos + 1) ancs x (by omega) hx, ihb (pos + 1 + a.size) ancs x (by omega) hx⟩
  | box a ih | diamond a ih =>
    intro pos ancs x hbase hx; exact ih (pos + 1) ancs x hbase hx
  | mu p a ih | nu p a ih =>
    intro pos ancs x hbase hx
    simp only [maxProp] at hbase
    exact Or.inr (ih (pos + 1) (ancs ++ [(pos, p)]) x (by omega) hx)

private theorem alphaRename_wellFormed (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)),
      maxProp φ < base → (alphaRename base φ pos ancs).WellFormed := by
  induction φ with
  | bot | top | negVar _ => intros; trivial
  | var p => intro _ ancs _; simp only [alphaRename]; cases lookupAnc ancs p <;> trivial
  | or a b iha ihb | and a b iha ihb =>
    intro pos ancs hbase
    simp only [maxProp] at hbase
    exact ⟨iha (pos + 1) ancs (by omega), ihb (pos + 1 + a.size) ancs (by omega)⟩
  | box a ih | diamond a ih => intro pos ancs hbase; exact ih (pos + 1) ancs hbase
  | mu p a ih | nu p a ih =>
    intro pos ancs hbase
    simp only [maxProp] at hbase
    exact ⟨alphaRename_positiveIn_ge base a (pos + 1) (ancs ++ [(pos, p)]) (base + pos)
        (by omega) (by omega),
      ih (pos + 1) (ancs ++ [(pos, p)]) (by omega)⟩

private theorem alphaRename_uniqueBinder (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos : ℕ) (ancs : List (ℕ × ℕ)) {θ₁ θ₂ : MuFormula ℕ} {q : ℕ},
      θ₁ ∈ (alphaRename base φ pos ancs).subformulas →
      θ₂ ∈ (alphaRename base φ pos ancs).subformulas →
      θ₁.boundVar? = some q → θ₂.boundVar? = some q → θ₁ = θ₂ := by
  induction φ with
  | bot | top | negVar _ =>
    intro _ _ θ₁ _ _ h1 _ hb1 _
    simp only [alphaRename, MuFormula.subformulas_bot, MuFormula.subformulas_top,
      MuFormula.subformulas_negVar, Finset.mem_singleton] at h1
    subst h1; simp at hb1
  | var p =>
    intro _ ancs θ₁ _ _ h1 _ hb1 _
    simp only [alphaRename] at h1
    cases hlu : lookupAnc ancs p with
    | none =>
      rw [hlu] at h1; simp only [MuFormula.subformulas_var, Finset.mem_singleton] at h1
      subst h1; simp at hb1
    | some j =>
      rw [hlu] at h1; simp only [MuFormula.subformulas_var, Finset.mem_singleton] at h1
      subst h1; simp at hb1
  | or a b iha ihb | and a b iha ihb =>
    intro pos ancs θ₁ θ₂ q h1 h2 hb1 hb2
    simp only [alphaRename, MuFormula.subformulas_or, MuFormula.subformulas_and, Finset.mem_insert,
      Finset.mem_union] at h1 h2
    rcases h1 with rfl | h1a | h1b
    · simp at hb1
    · rcases h2 with rfl | h2a | h2b
      · simp at hb2
      · exact iha (pos + 1) ancs h1a h2a hb1 hb2
      · have hq1 := alphaRename_boundVars_range base a (pos + 1) ancs
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1a, hb1⟩)
        have hq2 := alphaRename_boundVars_range base b (pos + 1 + a.size) ancs
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2b, hb2⟩)
        omega
    · rcases h2 with rfl | h2a | h2b
      · simp at hb2
      · have hq1 := alphaRename_boundVars_range base b (pos + 1 + a.size) ancs
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1b, hb1⟩)
        have hq2 := alphaRename_boundVars_range base a (pos + 1) ancs
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2a, hb2⟩)
        omega
      · exact ihb (pos + 1 + a.size) ancs h1b h2b hb1 hb2
  | box a ih | diamond a ih =>
    intro pos ancs θ₁ θ₂ q h1 h2 hb1 hb2
    simp only [alphaRename, MuFormula.subformulas_box, MuFormula.subformulas_diamond,
      Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1a
    · simp at hb1
    · rcases h2 with rfl | h2a
      · simp at hb2
      · exact ih (pos + 1) ancs h1a h2a hb1 hb2
  | mu p a ih | nu p a ih =>
    intro pos ancs θ₁ θ₂ q h1 h2 hb1 hb2
    simp only [alphaRename, MuFormula.subformulas_mu, MuFormula.subformulas_nu,
      Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1a
    · rcases h2 with rfl | h2a
      · rfl
      · simp only [MuFormula.boundVar?_mu, MuFormula.boundVar?_nu, Option.some.injEq] at hb1
        have hq2 := alphaRename_boundVars_range base a (pos + 1) (ancs ++ [(pos, p)])
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₂, h2a, hb2⟩)
        omega
    · rcases h2 with rfl | h2a
      · simp only [MuFormula.boundVar?_mu, MuFormula.boundVar?_nu, Option.some.injEq] at hb2
        have hq1 := alphaRename_boundVars_range base a (pos + 1) (ancs ++ [(pos, p)])
          (MuFormula.mem_boundVars_iff_exists_binder.mpr ⟨θ₁, h1a, hb1⟩)
        omega
      · exact ih (pos + 1) (ancs ++ [(pos, p)]) h1a h2a hb1 hb2

theorem alphaRename_normalForm (base : ℕ) (φ : MuFormula ℕ) (pos : ℕ)
    (ancs : List (ℕ × ℕ)) (hbase : maxProp φ < base) (hlt : ∀ jp ∈ ancs, jp.1 < pos) :
    (alphaRename base φ pos ancs).NormalForm where
  wellFormed := alphaRename_wellFormed base φ pos ancs hbase
  uniqueBinder := fun _ h1 _ h2 _ hb1 hb2 =>
    alphaRename_uniqueBinder base φ pos ancs h1 h2 hb1 hb2
  disjointFreeBound := by
    rw [Finset.disjoint_left]
    intro q hqf hqb
    have h2 := alphaRename_boundVars_range base φ pos ancs hqb
    rcases alphaRename_freeVars_mem base φ pos ancs hbase hqf with hlt1 | ⟨jp, hjp, hqeq⟩
    · omega
    · have := hlt jp hjp; omega

/-! ### Part 2: Subformula Positions and Enclosing Binders -/

/-- List of enclosing `(position, binderVar)` pairs along the path to preorder index `i` of `φ`. -/
@[expose] def ancsAt : MuFormula ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | .bot, _, _, ancs | .top, _, _, ancs | .var _, _, _, ancs | .negVar _, _, _, ancs => ancs
  | .or a b, pos, i, ancs | .and a b, pos, i, ancs =>
      if i = 0 then ancs
      else if i ≤ a.size then ancsAt a (pos + 1) (i - 1) ancs
      else ancsAt b (pos + 1 + a.size) (i - 1 - a.size) ancs
  | .box a, pos, i, ancs | .diamond a, pos, i, ancs =>
      if i = 0 then ancs else ancsAt a (pos + 1) (i - 1) ancs
  | .mu p a, pos, i, ancs | .nu p a, pos, i, ancs =>
      if i = 0 then ancs else ancsAt a (pos + 1) (i - 1) (ancs ++ [(pos, p)])

theorem subAt_zero (φ : MuFormula ℕ) : subAt φ 0 = φ := by
  cases φ <;> rfl

theorem subAt_mem_subformulas (φ : MuFormula ℕ) :
    ∀ i < φ.size, subAt φ i ∈ φ.subformulas := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    intro i _; simp
  | or a b iha ihb | and a b iha ihb =>
    intro i hi
    simp only [subAt_or, subAt_and, MuFormula.subformulas_or, MuFormula.subformulas_and,
      Finset.mem_insert, Finset.mem_union]
    split_ifs with h0 h1
    · left; rfl
    · right; left; exact iha (i - 1) (by omega)
    · right; right; exact ihb (i - 1 - a.size) (by simp at hi; omega)
  | box a ih | diamond a ih | mu _ a ih | nu _ a ih =>
    intro i hi
    simp only [subAt_box, subAt_diamond, subAt_mu, subAt_nu, MuFormula.subformulas_box,
      MuFormula.subformulas_diamond, MuFormula.subformulas_mu, MuFormula.subformulas_nu,
      Finset.mem_insert]
    split_ifs with h0
    · left; rfl
    · right; exact ih (i - 1) (by simp at hi; omega)

theorem subAt_subtree (φ : MuFormula ℕ) :
    ∀ {j i : ℕ}, j < φ.size → j ≤ i → i < j + (subAt φ j).size →
      subAt φ i = subAt (subAt φ j) (i - j) := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    intro j i hj _ hi
    simp only [MuFormula.size_bot, MuFormula.size_top, MuFormula.size_var,
      MuFormula.size_negVar] at hj
    have hj0 : j = 0 := by omega
    subst hj0; simp
  | box a ih | diamond a ih | mu _ a ih | nu _ a ih =>
    intro j i hj hji hi
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hi0 : i ≠ 0 := by omega
      simp only [subAt_box, subAt_diamond, subAt_mu, subAt_nu, hj0, hi0, ↓reduceIte] at hi ⊢
      have := ih (j := j - 1) (i := i - 1) (by simp at hj; omega) (by omega)
        (by omega)
      simpa [show i - 1 - (j - 1) = i - j by omega] using this
  | or a b iha ihb | and a b iha ihb =>
    intro j i hj hji hi
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hi0 : i ≠ 0 := by omega
      by_cases hj1 : j ≤ a.size
      · have hsz_le : j - 1 + (subAt a (j - 1)).size ≤ a.size := by
          obtain ⟨pref, suff, hlen, hsp⟩ := subAt_split a (j - 1) (by omega)
          have := congrArg List.length hsp
          simp only [MuFormula.toTokens_length, List.length_append, hlen] at this
          omega
        simp only [subAt_or, subAt_and, hj0, hj1, ↓reduceIte] at hi
        have hi1 : i ≤ a.size := by omega
        simp only [subAt_or, subAt_and, hj0, hj1, hi0, hi1, ↓reduceIte]
        have := iha (j := j - 1) (i := i - 1) (by omega) (by omega) (by omega)
        simpa [show i - 1 - (j - 1) = i - j by omega] using this
      · have hi1 : ¬ i ≤ a.size := by omega
        simp only [subAt_or, subAt_and, hj0, hj1, hi0, hi1, ↓reduceIte] at hi ⊢
        have := ihb (j := j - 1 - a.size) (i := i - 1 - a.size)
          (by simp at hj; omega) (by omega) (by omega)
        simpa [show i - 1 - a.size - (j - 1 - a.size) = i - j by omega] using this

theorem subAt_alphaRename (base : ℕ) (φ : MuFormula ℕ) :
    ∀ (pos i : ℕ) (ancs : List (ℕ × ℕ)), i < φ.size →
      subAt (alphaRename base φ pos ancs) i =
        alphaRename base (subAt φ i) (pos + i) (ancsAt φ pos i ancs) := by
  induction φ with
  | bot | top | negVar _ =>
    intro pos i ancs hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [ancsAt]
  | var p =>
    intro pos i ancs hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [ancsAt]; cases lookupAnc ancs p <;> rfl
  | or a b iha ihb | and a b iha ihb =>
    intro pos i ancs hi
    by_cases hi0 : i = 0
    · subst hi0; simp [subAt_zero, ancsAt]
    · by_cases hi1 : i ≤ a.size
      · simp only [alphaRename, subAt_or, subAt_and, ancsAt, hi0, hi1, alphaRename_size,
          ↓reduceIte]
        have h := iha (pos + 1) (i - 1) ancs (by omega)
        rwa [show pos + 1 + (i - 1) = pos + i by omega] at h
      · simp only [alphaRename, subAt_or, subAt_and, ancsAt, hi0, hi1, alphaRename_size,
          ↓reduceIte]
        have h := ihb (pos + 1 + a.size) (i - 1 - a.size) ancs
          (by simp at hi; omega)
        rwa [show pos + 1 + a.size + (i - 1 - a.size) = pos + i by omega] at h
  | box a ih | diamond a ih =>
    intro pos i ancs hi
    by_cases hi0 : i = 0
    · subst hi0; simp [subAt_zero, ancsAt]
    · simp only [alphaRename, subAt_box, subAt_diamond, ancsAt, hi0, ↓reduceIte]
      have h := ih (pos + 1) (i - 1) ancs (by simp at hi; omega)
      rwa [show pos + 1 + (i - 1) = pos + i by omega] at h
  | mu p a ih | nu p a ih =>
    intro pos i ancs hi
    by_cases hi0 : i = 0
    · subst hi0; simp [subAt_zero, ancsAt]
    · simp only [alphaRename, subAt_mu, subAt_nu, ancsAt, hi0, ↓reduceIte]
      have h := ih (pos + 1) (i - 1) (ancs ++ [(pos, p)]) (by simp at hi; omega)
      rwa [show pos + 1 + (i - 1) = pos + i by omega] at h

theorem maxProp_subAt_le (φ : MuFormula ℕ) :
    ∀ i < φ.size, maxProp (subAt φ i) ≤ maxProp φ := by
  induction φ with
  | bot | top | var _ | negVar _ => intro _ _; simp
  | or a b iha ihb | and a b iha ihb =>
    intro i hi
    simp only [subAt_or, subAt_and, maxProp]
    split_ifs with h0 h1
    · exact le_rfl
    · exact (iha (i - 1) (by omega)).trans (le_max_left _ _)
    · exact (ihb (i - 1 - a.size) (by simp at hi; omega)).trans (le_max_right _ _)
  | box a ih | diamond a ih =>
    intro i hi; simp only [subAt_box, subAt_diamond, maxProp]
    split_ifs with h0
    · exact le_rfl
    · exact ih (i - 1) (by simp at hi; omega)
  | mu p a ih | nu p a ih =>
    intro i hi; simp only [subAt_mu, subAt_nu, maxProp]
    split_ifs with h0
    · exact le_rfl
    · exact (ih (i - 1) (by simp at hi; omega)).trans (le_max_right _ _)

theorem ancsAt_spec (φ : MuFormula ℕ) :
    ∀ (pos i : ℕ) (ancs : List (ℕ × ℕ)), i < φ.size →
      (∀ jp ∈ ancs, jp.1 < pos) →
      List.Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) ancs →
      List.Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) (ancsAt φ pos i ancs) ∧
      (∀ jp ∈ ancsAt φ pos i ancs, jp.1 < pos + i) ∧
      (∀ j r, (j, r) ∈ ancsAt φ pos i ancs ↔
        (j, r) ∈ ancs ∨
          (pos ≤ j ∧ j < pos + i ∧ pos + i < j + (subAt φ (j - pos)).size ∧
            ∃ b, subAt φ (j - pos) = .mu r b ∨ subAt φ (j - pos) = .nu r b)) := by
  induction φ with
  | bot | top | var _ | negVar _ =>
    intro pos i ancs hi hlt hpw
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨hpw, fun jp h => by have := hlt jp h; omega, fun j r => ?_⟩
    simp only [ancsAt, iff_self_or]
    intro h; omega
  | box a ih | diamond a ih =>
    intro pos i ancs hi hlt hpw
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨hpw, fun jp h => by have := hlt jp h; omega, fun j r => ?_⟩
      simp only [ancsAt, ↓reduceIte, iff_self_or]; intro h; omega
    · simp only [ancsAt, hi0, ↓reduceIte]
      have hrec := ih (pos + 1) (i - 1) ancs (by simp at hi; omega)
        (fun jp h => by have := hlt jp h; omega) hpw
      refine ⟨hrec.1, fun jp h => by have := hrec.2.1 jp h; omega, fun j r => ?_⟩
      rw [hrec.2.2 j r]
      constructor
      · rintro (h | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl h
        · right
          have hne : j - pos ≠ 0 := by omega
          refine ⟨by omega, by omega, ?_, b, ?_⟩
          · simp only [subAt_box, subAt_diamond, hne, ↓reduceIte,
              show j - pos - 1 = j - (pos + 1) by omega]; omega
          · simp only [subAt_box, subAt_diamond, hne, ↓reduceIte,
              show j - pos - 1 = j - (pos + 1) by omega]; exact hb
      · rintro (h | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl h
        · by_cases hj0 : j = pos
          · subst hj0; simp at hb
          · right
            have hne : j - pos ≠ 0 := by omega
            simp only [subAt_box, subAt_diamond, hne, ↓reduceIte,
              show j - pos - 1 = j - (pos + 1) by omega] at h3 hb
            exact ⟨by omega, by omega, by omega, b, hb⟩
  | mu p a ih =>
    intro pos i ancs hi hlt hpw
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨hpw, fun jp h => by have := hlt jp h; omega, fun j r => ?_⟩
      simp only [ancsAt, ↓reduceIte, iff_self_or]; intro h; omega
    · simp only [ancsAt, hi0, ↓reduceIte]
      have hpw' : List.Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) (ancs ++ [(pos, p)]) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx⟩
      have hlt' : ∀ jp ∈ ancs ++ [(pos, p)], jp.1 < pos + 1 := by
        intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · have := hlt jp h; omega
        · omega
      have hrec := ih (pos + 1) (i - 1) (ancs ++ [(pos, p)])
        (by simp at hi; omega) hlt' hpw'
      refine ⟨hrec.1, fun jp h => by have := hrec.2.1 jp h; omega, fun j r => ?_⟩
      rw [hrec.2.2 j r]
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl h
        · right
          refine ⟨le_rfl, by omega, ?_, a, Or.inl (by simp)⟩
          simp only [Nat.sub_self, subAt_zero]; omega
        · right
          have hne : j - pos ≠ 0 := by omega
          have hsub : subAt (.mu p a) (j - pos) = subAt a (j - (pos + 1)) := by
            simp only [subAt_mu, hne, ↓reduceIte, show j - pos - 1 = j - (pos + 1) by omega]
          exact ⟨by omega, by omega, by rw [hsub]; omega, b, by rw [hsub]; exact hb⟩
      · rintro (h | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hj0 : j = pos
          · subst hj0
            simp only [Nat.sub_self, subAt_zero, reduceCtorEq, or_false, MuFormula.mu.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · right
            have hne : j - pos ≠ 0 := by omega
            have hsub : subAt (.mu p a) (j - pos) = subAt a (j - (pos + 1)) := by
              simp only [subAt_mu, hne, ↓reduceIte, show j - pos - 1 = j - (pos + 1) by omega]
            rw [hsub] at h3 hb
            exact ⟨by omega, by omega, by omega, b, hb⟩
  | nu p a ih =>
    intro pos i ancs hi hlt hpw
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨hpw, fun jp h => by have := hlt jp h; omega, fun j r => ?_⟩
      simp only [ancsAt, ↓reduceIte, iff_self_or]; intro h; omega
    · simp only [ancsAt, hi0, ↓reduceIte]
      have hpw' : List.Pairwise (fun x y : ℕ × ℕ => x.1 < y.1) (ancs ++ [(pos, p)]) := by
        rw [List.pairwise_append]
        exact ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact hlt x hx⟩
      have hlt' : ∀ jp ∈ ancs ++ [(pos, p)], jp.1 < pos + 1 := by
        intro jp hjp
        simp only [List.mem_append, List.mem_singleton] at hjp
        rcases hjp with h | rfl
        · have := hlt jp h; omega
        · omega
      have hrec := ih (pos + 1) (i - 1) (ancs ++ [(pos, p)])
        (by simp at hi; omega) hlt' hpw'
      refine ⟨hrec.1, fun jp h => by have := hrec.2.1 jp h; omega, fun j r => ?_⟩
      rw [hrec.2.2 j r]
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl h
        · right
          refine ⟨le_rfl, by omega, ?_, a, Or.inr (by simp)⟩
          simp only [Nat.sub_self, subAt_zero]; omega
        · right
          have hne : j - pos ≠ 0 := by omega
          have hsub : subAt (.nu p a) (j - pos) = subAt a (j - (pos + 1)) := by
            simp only [subAt_nu, hne, ↓reduceIte, show j - pos - 1 = j - (pos + 1) by omega]
          exact ⟨by omega, by omega, by rw [hsub]; omega, b, by rw [hsub]; exact hb⟩
      · rintro (h | ⟨h1, h2, h3, b, hb⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hj0 : j = pos
          · subst hj0
            simp only [Nat.sub_self, subAt_zero, reduceCtorEq, false_or, MuFormula.nu.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · right
            have hne : j - pos ≠ 0 := by omega
            have hsub : subAt (.nu p a) (j - pos) = subAt a (j - (pos + 1)) := by
              simp only [subAt_nu, hne, ↓reduceIte, show j - pos - 1 = j - (pos + 1) by omega]
            rw [hsub] at h3 hb
            exact ⟨by omega, by omega, by omega, b, hb⟩
  | or a b iha ihb | and a b iha ihb =>
    intro pos i ancs hi hlt hpw
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨hpw, fun jp h => by have := hlt jp h; omega, fun j r => ?_⟩
      simp only [ancsAt, ↓reduceIte, iff_self_or]; intro h; omega
    · by_cases hi1 : i ≤ a.size
      · simp only [ancsAt, hi0, hi1, ↓reduceIte]
        have hrec := iha (pos + 1) (i - 1) ancs (by omega)
          (fun jp h => by have := hlt jp h; omega) hpw
        refine ⟨hrec.1, fun jp h => by have := hrec.2.1 jp h; omega, fun j r => ?_⟩
        rw [hrec.2.2 j r]
        constructor
        · rintro (h | ⟨h1, h2, h3, c, hc⟩)
          · exact Or.inl h
          · right
            have hne : j - pos ≠ 0 := by omega
            have hle : j - pos ≤ a.size := by omega
            refine ⟨by omega, by omega, ?_, c, ?_⟩
            · simp only [subAt_or, subAt_and, hne, hle, ↓reduceIte,
                show j - pos - 1 = j - (pos + 1) by omega]
              omega
            · simp only [subAt_or, subAt_and, hne, hle, ↓reduceIte,
                show j - pos - 1 = j - (pos + 1) by omega]
              exact hc
        · rintro (h | ⟨h1, h2, h3, c, hc⟩)
          · exact Or.inl h
          · by_cases hj0 : j = pos
            · subst hj0; simp at hc
            · right
              have hne : j - pos ≠ 0 := by omega
              have hle : j - pos ≤ a.size := by omega
              simp only [subAt_or, subAt_and, hne, hle, ↓reduceIte,
                show j - pos - 1 = j - (pos + 1) by omega] at h3 hc
              exact ⟨by omega, by omega, by omega, c, hc⟩
      · simp only [ancsAt, hi0, hi1, ↓reduceIte]
        have hrec := ihb (pos + 1 + a.size) (i - 1 - a.size) ancs
          (by simp at hi; omega) (fun jp h => by have := hlt jp h; omega) hpw
        refine ⟨hrec.1, fun jp h => by have := hrec.2.1 jp h; omega, fun j r => ?_⟩
        rw [hrec.2.2 j r]
        constructor
        · rintro (h | ⟨h1, h2, h3, c, hc⟩)
          · exact Or.inl h
          · right
            have hne : j - pos ≠ 0 := by omega
            have hgt : ¬ j - pos ≤ a.size := by omega
            refine ⟨by omega, by omega, ?_, c, ?_⟩
            · simp only [subAt_or, subAt_and, hne, hgt, ↓reduceIte,
                show j - pos - 1 - a.size = j - (pos + 1 + a.size) by omega]
              omega
            · simp only [subAt_or, subAt_and, hne, hgt, ↓reduceIte,
                show j - pos - 1 - a.size = j - (pos + 1 + a.size) by omega]
              exact hc
        · rintro (h | ⟨h1, h2, h3, c, hc⟩)
          · exact Or.inl h
          · by_cases hj0 : j = pos
            · subst hj0; simp at hc
            · by_cases hj1 : j - pos ≤ a.size
              · have hne : j - pos ≠ 0 := by omega
                simp only [subAt_or, subAt_and, hne, hj1, ↓reduceIte] at h3
                obtain ⟨pref, suff, hlen, hsp⟩ := subAt_split a (j - pos - 1) (by omega)
                have hlen_eq := congrArg List.length hsp
                simp only [MuFormula.toTokens_length, List.length_append, hlen] at hlen_eq
                omega
              · right
                have hne : j - pos ≠ 0 := by omega
                simp only [subAt_or, subAt_and, hne, hj1, ↓reduceIte,
                  show j - pos - 1 - a.size = j - (pos + 1 + a.size) by omega] at h3 hc
                exact ⟨by omega, by omega, by omega, c, hc⟩

private theorem find?_eq_of_pairwise_gt {l₁ : List ℕ} {l₂ : List (ℕ × ℕ)}
    {P₁ : ℕ → Bool} {p : ℕ}
    (hpw₁ : List.Pairwise (fun x y => y < x) l₁)
    (hpw₂ : List.Pairwise (fun x y : ℕ × ℕ => y.1 < x.1) l₂)
    (hiff : ∀ j, (j ∈ l₁ ∧ P₁ j = true) ↔ (∃ r, (j, r) ∈ l₂ ∧ r = p)) :
    l₁.find? P₁ = (l₂.find? fun jp => decide (jp.2 = p)).map Prod.fst := by
  have hmax₁ : ∀ j₁, l₁.find? P₁ = some j₁ → ∀ j ∈ l₁, P₁ j = true → j ≤ j₁ := by
    intro j₁ hf j hj hP
    obtain ⟨_, a, b, heq, hnone⟩ := List.find?_eq_some_iff_append.mp hf
    rw [heq] at hj hpw₁
    simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with hja | rfl | hjb
    · exact absurd hP (by simpa using hnone j hja)
    · exact le_rfl
    · rw [List.pairwise_append] at hpw₁
      have := (List.pairwise_cons.mp hpw₁.2.1).1 j hjb
      omega
  have hmax₂ : ∀ jp₂, l₂.find? (fun jp => decide (jp.2 = p)) = some jp₂ →
      ∀ jp ∈ l₂, jp.2 = p → jp.1 ≤ jp₂.1 := by
    intro jp₂ hf jp hjp hr
    obtain ⟨_, a, b, heq, hnone⟩ := List.find?_eq_some_iff_append.mp hf
    rw [heq] at hjp hpw₂
    simp only [List.mem_append, List.mem_cons] at hjp
    rcases hjp with hja | rfl | hjb
    · exact absurd (decide_eq_true hr) (by simpa using hnone jp hja)
    · exact le_rfl
    · rw [List.pairwise_append] at hpw₂
      have := (List.pairwise_cons.mp hpw₂.2.1).1 jp hjb
      omega
  cases hf₁ : l₁.find? P₁ with
  | none =>
    cases hf₂ : l₂.find? (fun jp => decide (jp.2 = p)) with
    | none => rfl
    | some jp₂ =>
      have hmem₂ := List.mem_of_find?_eq_some hf₂
      have hsat₂ : jp₂.2 = p := by simpa using List.find?_some hf₂
      obtain ⟨hmem₁, hsat₁⟩ := (hiff jp₂.1).mpr ⟨jp₂.2, hmem₂, hsat₂⟩
      exact absurd hsat₁ (by simp [List.find?_eq_none.mp hf₁ jp₂.1 hmem₁])
  | some j₁ =>
    cases hf₂ : l₂.find? (fun jp => decide (jp.2 = p)) with
    | none =>
      have hmem₁ := List.mem_of_find?_eq_some hf₁
      have hsat₁ := List.find?_some hf₁
      obtain ⟨r, hmem₂, rfl⟩ := (hiff j₁).mp ⟨hmem₁, hsat₁⟩
      have h := List.find?_eq_none.mp hf₂ (j₁, r) hmem₂
      simp at h
    | some jp₂ =>
      simp only [Option.map_some, Option.some.injEq]
      have hmem₁ := List.mem_of_find?_eq_some hf₁
      have hsat₁ := List.find?_some hf₁
      have hmem₂ := List.mem_of_find?_eq_some hf₂
      have hsat₂ : jp₂.2 = p := by simpa using List.find?_some hf₂
      obtain ⟨r, hr_mem, rfl⟩ := (hiff j₁).mp ⟨hmem₁, hsat₁⟩
      obtain ⟨h2_mem, h2_sat⟩ := (hiff jp₂.1).mpr ⟨jp₂.2, hmem₂, hsat₂⟩
      have hle1 := hmax₂ jp₂ hf₂ (j₁, r) hr_mem rfl
      have hle2 := hmax₁ j₁ hf₁ jp₂.1 h2_mem h2_sat
      omega

theorem tokEnclosingBinder_eq_lookupAnc (φ : MuFormula ℕ) {i : ℕ} (hi : i < φ.size)
    (p : ℕ) :
    tokEnclosingBinder φ.toTokens i p = lookupAnc (ancsAt φ 0 i []) p := by
  rw [tokEnclosingBinder_eq, lookupAnc_eq_find]
  have hspec := ancsAt_spec φ 0 i [] hi (by simp) List.Pairwise.nil
  refine find?_eq_of_pairwise_gt ?_ ?_ ?_
  · rw [List.pairwise_reverse]
    exact List.pairwise_lt_range
  · rw [List.pairwise_reverse]
    exact hspec.1
  · intro j
    rw [List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨hjlt, hcond⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨⟨htag, hvar⟩, hend⟩ := hcond
      have hj_sz : j < φ.size := by omega
      have hget : φ.toTokens.getD j (0, 0) =
          (subAt φ j).toTokens[0]'(by rw [MuFormula.toTokens_length]; exact (subAt φ j).size_pos)
            := by
        have hj' : j < φ.toTokens.length := by rw [MuFormula.toTokens_length]; exact hj_sz
        rw [show φ.toTokens.getD j (0, 0) = φ.toTokens[j]'hj' by simp [List.getD, hj']]
        exact toTokens_getElem_eq_head φ hj_sz
      rw [hget] at htag hvar
      rw [tokEndPos_subAt φ hj_sz] at hend
      have hbinder : ∃ b, subAt φ j = .mu p b ∨ subAt φ j = .nu p b := by
        cases hsub : subAt φ j with
        | bot | top | var _ | negVar _ | or _ _ | and _ _ | box _ | diamond _ =>
          rw [hsub] at htag; simp at htag
        | mu q b =>
          rw [hsub] at hvar; simp only [MuFormula.toTokens_mu, List.getElem_cons_zero] at hvar
          subst hvar; exact ⟨b, Or.inl rfl⟩
        | nu q b =>
          rw [hsub] at hvar; simp only [MuFormula.toTokens_nu, List.getElem_cons_zero] at hvar
          subst hvar; exact ⟨b, Or.inr rfl⟩
      refine ⟨p, ?_, rfl⟩
      rw [List.mem_reverse, hspec.2.2 j p]
      right; simpa using ⟨hjlt, hend, hbinder⟩
    · rintro ⟨r, hmem, rfl⟩
      rw [List.mem_reverse, hspec.2.2 j r] at hmem
      rcases hmem with hnil | ⟨_, hjlt, hend, b, hb⟩
      · simp at hnil
      · simp only [Nat.zero_add, Nat.sub_zero] at hjlt hend hb
        have hj_sz : j < φ.size := by omega
        refine ⟨hjlt, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        have hget : φ.toTokens.getD j (0, 0) =
            (subAt φ j).toTokens[0]'(by
              rw [MuFormula.toTokens_length]; exact (subAt φ j).size_pos) := by
          have hj' : j < φ.toTokens.length := by rw [MuFormula.toTokens_length]; exact hj_sz
          rw [show φ.toTokens.getD j (0, 0) = φ.toTokens[j]'hj' by simp [List.getD, hj']]
          exact toTokens_getElem_eq_head φ hj_sz
        rw [hget, tokEndPos_subAt φ hj_sz]
        rcases hb with hmu | hnu
        · rw [hmu] at hend ⊢; exact ⟨⟨Or.inl rfl, rfl⟩, hend⟩
        · rw [hnu] at hend ⊢; exact ⟨⟨Or.inr rfl, rfl⟩, hend⟩

end Papers.arxiv_1602_00912
