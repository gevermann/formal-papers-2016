module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.SemiringExamples

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Finite.Lattice

/-!
# Linear Semiring Coterms, Star-Continuity, and Explicit Regular Unwindings

This module formalizes the quasi-regular family $\mathsf{LT}$ of linear coterms over the semiring
signature `{0, 1, +, ·}`, explicit regular coterm unwindings, star-continuity in
`CountableLanguage`, and the concrete $\{a^n b^n\}$ unwinding from Section 6 of Zoltán Ésik and
Dexter Kozen, "On Free $\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
`Regalg.tex`, lines 596–601, 620–644, 658–681):

1. **Linear coterms (`Coterm.IsLinear`, `linearSemiringFamily`)**:
   regular coterms over `SemiringOp` in which no cycle in the finite subtree graph traverses the
   left child (`0`) of a multiplication node `SemiringOp.mul`. Closure under `⊥`, `var`, `op`, and
   simultaneous substitution `bind` (via the Pigeonhole Principle on the finite set of subtrees)
   packages `linearSemiringFamily : QuasiRegularFamily SemiringSig` with
   `linearSemiringFamily < QuasiRegularFamily.regular SemiringSig`.
2. **Explicit linear unwindings (`Coterm.starLoop`, `Coterm.starTree`, `Coterm.starContTree`)**:
   least fixpoints in `Coterm SemiringOp X` unwinding $y = b \cdot y + c$, $u = 1 + t \cdot u$,
   and the star-continuity system $x = a \cdot y$, $y = b \cdot y + c$ (`Regalg.tex`, lines
   625–643), proved regular and linear whenever their parameters are linear, together with their
   evaluations in `CountableLanguage` and star-continuity $a b^* c = \sup_{n \ge 0} a b^n c$.
3. **Example 6.4 (`\label{ex:ex4}`, Concrete $\{a^n b^n\}$ Unwinding, lines 658–681)**:
   the regular (non-linear) coterm `Coterm.anbnTree a b` unwinding $x = (a \cdot x \cdot b) + 1$
   and its evaluation in `CountableLanguage X` to $\{a^n b^n \mid n \ge 0\} \in
   \mathrm{contextFreeLanguageSubalgebra}\,X$.

All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_1612_02106`:
- `Coterm.IsLinear`, `Coterm.isLinear_bot`, `Coterm.isLinear_var`, `Coterm.isLinear_subtree`,
  `Coterm.isLinear_op`, `Coterm.isLinear_bind`, `Coterm.isLinear_map`.
- `linearSemiringFamily`, `mem_linearSemiringFamily`, `linearSemiringFamily_le_regular`,
  `linearSemiringFamily_lt_regular`.
- `Coterm.starLoopStep`, `Coterm.starLoopStep_apply`, `Coterm.starLoop`,
  `Coterm.monotoneTendsto_starLoop`, `Coterm.starLoop_eq`, `Coterm.isRegular_starLoop`,
  `Coterm.isLinear_starLoop`.
- `Coterm.starTreeStep`, `Coterm.starTreeStep_apply`, `Coterm.starTree`,
  `Coterm.monotoneTendsto_starTree`, `Coterm.starTree_eq`, `Coterm.isRegular_starTree`,
  `Coterm.isLinear_starTree`.
- `Coterm.starContTree`, `Coterm.starContTree_eq`, `Coterm.isLinear_starContTree`.
- `Coterm.anbnStep`, `Coterm.anbnStep_apply`, `Coterm.anbnTree`,
  `Coterm.monotoneTendsto_anbnTree`, `Coterm.anbnTree_eq`, `Coterm.isRegular_anbnTree`,
  `Coterm.not_isLinear_anbnTree`.
- `evalHom_starTree_countableLanguage`, `evalHom_starLoop_countableLanguage`,
  `evalHom_starContTree_countableLanguage`, `isLUB_starCont_language`,
  `isLUB_starContTree_countableLanguage`, `anbnLanguage`, `evalHom_anbnTree_countableLanguage`,
  `anbnTree_mem_contextFreeLanguageSubalgebra`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

open scoped Computability

universe u v

/-- Local ordered `SemiringSig`-algebra instance on `Coterm SemiringOp X`. -/
local instance instOrderedAlgebraCotermSemiringOp (X : Type u) :
    OrderedAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instOrderedAlgebra (Sig := SemiringSig)

/-- Local $\omega$-chain-completeness instance on `Coterm SemiringOp X`. -/
local instance instIsOmegaChainCompleteCotermSemiringOp (X : Type u) :
    Order.IsOmegaChainComplete (Coterm SemiringOp X) :=
  Coterm.instIsOmegaChainComplete (Sig := SemiringSig)

/-- Local $\omega$-continuous `SemiringSig`-algebra instance on `Coterm SemiringOp X`. -/
local instance instIsOmegaContinuousAlgebraCotermSemiringOp (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instIsOmegaContinuousAlgebra (Sig := SemiringSig)

/-! ### Linear Semiring Coterms and the Quasi-Regular Family $\mathsf{LT}$ -/

section LinearCoterms

private theorem subtree_op_cons_append {X : Type u} {n : ℕ} (f : SemiringOp n)
    (args : Fin n → Coterm SemiringOp X) (i : Fin n) (r : List ℕ) :
    (Coterm.op f args).subtree (i.val :: r) = (args i).subtree r := by
  rw [show (i.val :: r : List ℕ) = [i.val] ++ r from rfl, ← Coterm.subtree_append,
    Coterm.subtree_op_cons f args i]

private theorem subtree_op_cons_zero {X : Type u} (f : SemiringOp 2)
    (args : Fin 2 → Coterm SemiringOp X) (r : List ℕ) :
    (Coterm.op f args).subtree (0 :: r) = (args 0).subtree r :=
  subtree_op_cons_append f args 0 r

private theorem subtree_op_cons_one {X : Type u} (f : SemiringOp 2)
    (args : Fin 2 → Coterm SemiringOp X) (r : List ℕ) :
    (Coterm.op f args).subtree (1 :: r) = (args 1).subtree r :=
  subtree_op_cons_append f args 1 r

/-- A partial coterm over `SemiringOp` is *linear* if it is regular (finitely many distinct
subtrees) and no cycle in its subtree graph traverses the left child (`0`) of a multiplication
node `SemiringOp.mul` (`Regalg.tex`, lines 596–601). -/
@[expose] def Coterm.IsLinear {X : Type u} (t : Coterm SemiringOp X) : Prop :=
  t.IsRegular ∧
    ∀ (p q : List ℕ), t.label p = some (.op 2 SemiringOp.mul) →
      t.subtree (p ++ 0 :: q) ≠ t.subtree p

/-- The bottom coterm `⊥` is linear. -/
theorem Coterm.isLinear_bot {X : Type u} : (⊥ : Coterm SemiringOp X).IsLinear :=
  ⟨Coterm.isRegular_bot, fun p _ hp ↦ by simp at hp⟩

/-- Every variable coterm `var x` is linear. -/
theorem Coterm.isLinear_var {X : Type u} (x : X) :
    (Coterm.var (ops := SemiringOp) x).IsLinear :=
  ⟨Coterm.isRegular_var x, fun p _ hp ↦ by
    obtain ⟨_, h⟩ := Coterm.label_var_eq_some_iff.mp hp
    cases h⟩

/-- Every subtree of a linear coterm is linear. -/
theorem Coterm.isLinear_subtree {X : Type u} {t : Coterm SemiringOp X}
    (ht : t.IsLinear) (r : List ℕ) : (t.subtree r).IsLinear := by
  refine ⟨?_, ?_⟩
  · refine ht.1.subset ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨r ++ p, (Coterm.subtree_append t r p).symm⟩
  · intro p q hp heq
    rw [Coterm.label_subtree] at hp
    rw [Coterm.subtree_append, Coterm.subtree_append, ← List.append_assoc] at heq
    exact ht.2 (r ++ p) q hp heq

/-- Linear coterms are closed under all semiring operations `{0, 1, +, ·}`. -/
theorem Coterm.isLinear_op {X : Type u} {n : ℕ} (f : SemiringOp n)
    {args : Fin n → Coterm SemiringOp X} (h : ∀ i, (args i).IsLinear) :
    (Coterm.op f args).IsLinear := by
  refine ⟨Coterm.isRegular_op f (fun i ↦ (h i).1), ?_⟩
  intro p q hp heq
  cases p with
  | nil =>
    simp only [Coterm.label_op_nil, Option.some.injEq, CotermLabel.op.injEq] at hp
    rcases hp with ⟨rfl, hf⟩
    obtain rfl := eq_of_heq hf
    have hsub0 : (Coterm.op SemiringOp.mul args).subtree (0 :: q) = (args 0).subtree q :=
      subtree_op_cons_append SemiringOp.mul args 0 q
    rw [List.nil_append, Coterm.subtree_nil, hsub0] at heq
    have hlab : (args 0).label q = some (.op 2 SemiringOp.mul) := by
      rw [← List.append_nil q, ← Coterm.label_subtree, heq, Coterm.label_op_nil]
    have hcyc : (args 0).subtree (q ++ 0 :: q) = (args 0).subtree q := by
      conv_lhs => rw [← Coterm.subtree_append, heq, hsub0]
    exact (h 0).2 q q hlab hcyc
  | cons k p' =>
    simp only [Coterm.label_op_cons] at hp
    split_ifs at hp with hk
    rw [List.cons_append, subtree_op_cons_append f args ⟨k, hk⟩ p',
      subtree_op_cons_append f args ⟨k, hk⟩ (p' ++ 0 :: q)] at heq
    exact (h ⟨k, hk⟩).2 p' q hp heq

private theorem flatten_replicate_add {α : Type*} (n m : ℕ) (r : List α) :
    (List.replicate (n + m) r).flatten =
      (List.replicate n r).flatten ++ (List.replicate m r).flatten := by
  rw [List.replicate_add, List.flatten_append]

private theorem subtree_bind_iter_eq {Y : Type v}
    {u : Coterm SemiringOp Y} {r : List ℕ} (hstep : u.subtree r = u) :
    ∀ n : ℕ, u.subtree (List.replicate n r).flatten = u
  | 0 => by simp [Coterm.subtree_nil]
  | n + 1 => by
    rw [flatten_replicate_add n 1 r, List.replicate_one, List.flatten_singleton,
      ← Coterm.subtree_append, subtree_bind_iter_eq hstep n, hstep]

/-- Linear coterms are closed under simultaneous substitution `Coterm.bind` (by the Pigeonhole
Principle on the finite set of subtrees of `t`). -/
theorem Coterm.isLinear_bind {X : Type u} {Y : Type v}
    {t : Coterm SemiringOp X} {σ : X → Coterm SemiringOp Y}
    (ht : t.IsLinear) (hσ : ∀ x ∈ t.vars, (σ x).IsLinear) :
    (t.bind σ).IsLinear := by
  refine ⟨Coterm.isRegular_bind ht.1 (fun x hx ↦ (hσ x hx).1), ?_⟩
  intro p q hp heq
  rcases Coterm.label_bind_eq_some_iff.mp hp with ⟨m, f, hmf, ht_p⟩ | ⟨p₁, p₂, x, hp_eq, ht₁, hσ₂⟩
  · injection hmf with hm hf
    subst hm
    obtain rfl := eq_of_heq hf
    have hno : ∀ p₁ p₂ x, p = p₁ ++ p₂ → t.label p₁ ≠ some (.var x) := by
      intro p₁ p₂ x hp_eq hvar
      cases p₂ with
      | nil => rw [List.append_nil] at hp_eq; rw [hp_eq, hvar] at ht_p; cases ht_p
      | cons k p₂' =>
        rw [hp_eq, Coterm.label_append_of_var hvar (List.cons_ne_nil k p₂')] at ht_p
        cases ht_p
    have hsub_p : (t.bind σ).subtree p = (t.subtree p).bind σ :=
      Coterm.subtree_bind_of_no_var_prefix hno
    let s : Coterm SemiringOp X := t.subtree p
    have hs_lin : s.IsLinear := Coterm.isLinear_subtree ht p
    have hstep : (s.bind σ).subtree (0 :: q) = s.bind σ := by
      rw [← hsub_p, Coterm.subtree_append, heq]
    let r : List ℕ := 0 :: q
    let w : ℕ → List ℕ := fun n ↦ (List.replicate n r).flatten
    have hiter : ∀ n : ℕ, (s.bind σ).subtree (w n) = s.bind σ :=
      subtree_bind_iter_eq hstep
    have hlab_s : (s.bind σ).label [] = some (.op 2 SemiringOp.mul) := by
      rw [← hsub_p, Coterm.label_subtree, List.append_nil, hp]
    by_cases hvar : ∃ n p₁ p₂ x, w n = p₁ ++ p₂ ∧ s.label p₁ = some (.var x)
    · rcases hvar with ⟨n, p₁, p₂, x, hwn, hs₁⟩
      have hx_mem : x ∈ t.vars := ⟨p ++ p₁, by rw [← Coterm.label_subtree]; exact hs₁⟩
      have heq1 : (σ x).subtree p₂ = s.bind σ := by
        rw [← Coterm.subtree_bind_of_var_prefix hs₁, ← hwn, hiter n]
      have heq2 : (σ x).subtree (p₂ ++ 0 :: q) = s.bind σ := by
        rw [← Coterm.subtree_bind_of_var_prefix hs₁, ← List.append_assoc, ← hwn]
        have hwsucc : w (n + 1) = w n ++ r := by
          dsimp [w]
          rw [flatten_replicate_add n 1 r, List.replicate_one, List.flatten_singleton]
        rw [← hwsucc, hiter (n + 1)]
      have hlab_σ : (σ x).label p₂ = some (.op 2 SemiringOp.mul) := by
        rw [← List.append_nil p₂, ← Coterm.label_subtree, heq1, hlab_s]
      exact (hσ x hx_mem).2 p₂ q hlab_σ (heq2.trans heq1.symm)
    · push Not at hvar
      have hlab_w : ∀ n : ℕ, s.label (w n) = some (.op 2 SemiringOp.mul) := by
        intro n
        have hbn : (s.bind σ).label (w n) = some (.op 2 SemiringOp.mul) := by
          rw [← List.append_nil (w n), ← Coterm.label_subtree, hiter n, hlab_s]
        rcases Coterm.label_bind_eq_some_iff.mp hbn with
          ⟨m', f', hmf', hsn⟩ | ⟨p₁, p₂, x, hwn, hs₁, _⟩
        · injection hmf' with hm' hf'
          subst hm'
          obtain rfl := eq_of_heq hf'
          exact hsn
        · exact False.elim (hvar n p₁ p₂ x hwn hs₁)
      have _ : Finite (Set.range s.subtree) := hs_lin.1.to_subtype
      let f_sub : ℕ → Set.range s.subtree := fun n ↦ ⟨s.subtree (w n), ⟨w n, rfl⟩⟩
      obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f_sub
      have hsub_eq : s.subtree (w i) = s.subtree (w j) := congrArg Subtype.val hfeq
      suffices hlt : ∀ a b : ℕ, a < b → s.subtree (w a) = s.subtree (w b) → False by
        rcases lt_or_gt_of_ne hij with hlt' | hgt'
        · exact hlt i j hlt' hsub_eq
        · exact hlt j i hgt' hsub_eq.symm
      intro a b hab heq_ab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
      have hwb : w (a + k + 1) = w a ++ 0 :: (q ++ w k) := by
        dsimp [w]
        rw [show a + k + 1 = a + (1 + k) by omega, flatten_replicate_add a (1 + k) r,
          flatten_replicate_add 1 k r, List.replicate_one, List.flatten_singleton]
        rfl
      rw [hwb] at heq_ab
      exact hs_lin.2 (w a) (q ++ w k) (hlab_w a) heq_ab.symm
  · subst hp_eq
    have hx_mem : x ∈ t.vars := ⟨p₁, ht₁⟩
    rw [Coterm.subtree_bind_of_var_prefix ht₁, List.append_assoc,
      Coterm.subtree_bind_of_var_prefix ht₁] at heq
    exact (hσ x hx_mem).2 p₂ q hσ₂ heq

/-- Linear coterms are closed under variable relabeling `Coterm.map`. -/
theorem Coterm.isLinear_map {X : Type u} {Y : Type v} (g : X → Y)
    {t : Coterm SemiringOp X} (ht : t.IsLinear) : (t.map g).IsLinear := by
  rw [Coterm.map_eq_bind_var]
  exact Coterm.isLinear_bind ht (fun x _ ↦ Coterm.isLinear_var (g x))

/-- The quasi-regular family $\mathsf{LT}$ of linear coterms over `SemiringSig` (`Regalg.tex`,
lines 596–601, 620–623). -/
@[expose] def linearSemiringFamily : QuasiRegularFamily SemiringSig where
  subalg X :=
    { carrier := { t | t.IsLinear }
      bot_mem' := Coterm.isLinear_bot
      op_mem' := fun f _ ha ↦ Coterm.isLinear_op f ha }
  var_mem' := Coterm.isLinear_var
  map_omegaHom_mem' := fun {_ _} h hvar {_} ht ↦ by
    have heq : h = Coterm.bindHom (fun x ↦ h (.var x)) :=
      Coterm.hom_ext fun x ↦ by rw [Coterm.bindHom_apply, Coterm.bind_var]
    rw [heq]
    exact Coterm.isLinear_bind ht (fun x _ ↦ hvar x)

@[simp, grind =]
theorem mem_linearSemiringFamily {X : Type} {t : Coterm SemiringOp X} :
    t ∈ linearSemiringFamily.subalg X ↔ t.IsLinear := Iff.rfl

/-- Every linear semiring coterm is regular: $\mathsf{LT} \le \mathsf{RT}$. -/
theorem linearSemiringFamily_le_regular :
    linearSemiringFamily ≤ QuasiRegularFamily.regular SemiringSig :=
  fun _ _ ht ↦ ht.1

end LinearCoterms

/-! ### Explicit Regular and Linear Coterm Unwindings -/

section Unwindings

private theorem isOmegaContinuous_op_pair {X : Type u} (f : SemiringOp 2)
    (g₀ g₁ : Coterm SemiringOp X → Coterm SemiringOp X)
    (h₀ : Order.IsOmegaContinuous g₀) (h₁ : Order.IsOmegaContinuous g₁) :
    Order.IsOmegaContinuous (fun u ↦ Coterm.op f ![g₀ u, g₁ u]) := by
  rw [Order.isOmegaContinuous_iff_isLUB]
  intro c x hc hx
  have h0 := (Order.isOmegaContinuous_iff_isLUB.mp h₀) hc hx
  have h1 := (Order.isOmegaContinuous_iff_isLUB.mp h₁) hc hx
  let E : Fin 2 → Set (Coterm SemiringOp X) := ![Set.range (g₀ ∘ c), Set.range (g₁ ∘ c)]
  have hop := Coterm.op_isLUB f (E := E) (u := ![g₀ x, g₁ x])
    (fun i ↦ by fin_cases i <;> exact Set.range_nonempty _)
    (fun i ↦ by fin_cases i <;> [exact h0; exact h1])
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hop.1 ⟨![g₀ (c n), g₁ (c n)], fun i ↦ by fin_cases i <;> exact ⟨n, rfl⟩, rfl⟩
  · intro u hU
    apply hop.2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n, g₀ (c n) = a 0 := ha 0
    obtain ⟨n₁, hn₁⟩ : ∃ n, g₁ (c n) = a 1 := ha 1
    let N := max n₀ n₁
    have hle : Coterm.op f a ≤ Coterm.op f ![g₀ (c N), g₁ (c N)] := by
      rw [Coterm.op_le_op_iff]
      intro i
      fin_cases i
      · dsimp; rw [← hn₀]; exact h₀.monotone (hc (le_max_left n₀ n₁))
      · dsimp; rw [← hn₁]; exact h₁.monotone (hc (le_max_right n₀ n₁))
    exact hle.trans (hU ⟨N, rfl⟩)

/-- One-step operator $u \mapsto (b \cdot u) + c$ for `Coterm.starLoop`. -/
@[expose] def Coterm.starLoopStep {X : Type u} (b c u : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  Coterm.op SemiringOp.add ![Coterm.op SemiringOp.mul ![b, u], c]

@[simp]
theorem Coterm.starLoopStep_apply {X : Type u} (b c u : Coterm SemiringOp X) :
    Coterm.starLoopStep b c u =
      Coterm.op SemiringOp.add ![Coterm.op SemiringOp.mul ![b, u], c] := rfl

/-- `Coterm.starLoopStep b c` is $\omega$-continuous on `Coterm SemiringOp X`. -/
theorem Coterm.isOmegaContinuous_starLoopStep {X : Type u} (b c : Coterm SemiringOp X) :
    Order.IsOmegaContinuous (Coterm.starLoopStep b c) :=
  isOmegaContinuous_op_pair SemiringOp.add
    (fun u ↦ Coterm.op SemiringOp.mul ![b, u]) (fun _ ↦ c)
    (isOmegaContinuous_op_pair SemiringOp.mul (fun _ ↦ b) id
      (Order.isOmegaContinuous_const b) Order.IsOmegaContinuous.id)
    (Order.isOmegaContinuous_const c)

/-- Explicit regular coterm unwinding of $y = b \cdot y + c$ (`Regalg.tex`, lines 625–643). -/
noncomputable def Coterm.starLoop {X : Type u} (b c : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starLoopStep b c)).choose

/-- `Coterm.starLoop b c` is the supremum of the monotone Kleene chain
`(Coterm.starLoopStep b c)^[n] ⊥`. -/
theorem Coterm.monotoneTendsto_starLoop {X : Type u} (b c : Coterm SemiringOp X) :
    Order.MonotoneTendsto (fun n ↦ (Coterm.starLoopStep b c)^[n] ⊥) (Coterm.starLoop b c) :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starLoopStep b c)).choose_spec.1

/-- Fixpoint unwinding equation for `Coterm.starLoop`: $y = (b \cdot y) + c$. -/
theorem Coterm.starLoop_eq {X : Type u} (b c : Coterm SemiringOp X) :
    Coterm.starLoop b c =
      Coterm.op SemiringOp.add ![Coterm.op SemiringOp.mul ![b, Coterm.starLoop b c], c] :=
  ((Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starLoopStep b c)).choose_spec.2.1.1).symm

private theorem subtree_starLoop_mem {X : Type u} (b c : Coterm SemiringOp X) :
    ∀ p : List ℕ, (Coterm.starLoop b c).subtree p ∈
      ({Coterm.starLoop b c, Coterm.op SemiringOp.mul ![b, Coterm.starLoop b c], ⊥} :
        Set (Coterm SemiringOp X)) ∪ Set.range b.subtree ∪ Set.range c.subtree := by
  intro p
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases p with
    | nil => rw [Coterm.subtree_nil]; simp
    | cons k p' =>
      rw [congrArg (fun u ↦ u.subtree (k :: p')) (Coterm.starLoop_eq b c)]
      match k with
      | 0 =>
        rw [subtree_op_cons_zero SemiringOp.add _ p', Matrix.cons_val_zero]
        cases p' with
        | nil => rw [Coterm.subtree_nil]; simp
        | cons j q =>
          match j with
          | 0 => rw [subtree_op_cons_zero SemiringOp.mul _ q]; exact Or.inl (Or.inr ⟨q, rfl⟩)
          | 1 =>
            rw [subtree_op_cons_one SemiringOp.mul _ q]
            exact ih q.length (by simp [← hlen]) q rfl
          | j' + 2 =>
            rw [Coterm.subtree_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ j' + 2)]; simp
      | 1 => rw [subtree_op_cons_one SemiringOp.add _ p']; exact Or.inr ⟨p', rfl⟩
      | k' + 2 => rw [Coterm.subtree_op_cons_of_ge SemiringOp.add _ (by omega : 2 ≤ k' + 2)]; simp

/-- `Coterm.starLoop b c` is regular whenever `b` and `c` are regular. -/
theorem Coterm.isRegular_starLoop {X : Type u} {b c : Coterm SemiringOp X}
    (hb : b.IsRegular) (hc : c.IsRegular) : (Coterm.starLoop b c).IsRegular :=
  ((((Set.finite_singleton _).insert _).insert _).union hb |>.union hc).subset
    (by rintro _ ⟨p, rfl⟩; exact subtree_starLoop_mem b c p)

/-- `Coterm.starLoop b c` is linear whenever `b` and `c` are linear. -/
theorem Coterm.isLinear_starLoop {X : Type u} {b c : Coterm SemiringOp X}
    (hb : b.IsLinear) (hc : c.IsLinear) : (Coterm.starLoop b c).IsLinear := by
  refine ⟨Coterm.isRegular_starLoop hb.1 hc.1, ?_⟩
  have hsub0 : ∀ r : List ℕ, (Coterm.starLoop b c).subtree (0 :: r) =
      (Coterm.op SemiringOp.mul ![b, Coterm.starLoop b c]).subtree r := fun r ↦ by
    rw [congrArg (fun u ↦ u.subtree (0 :: r)) (Coterm.starLoop_eq b c)]
    exact subtree_op_cons_zero SemiringOp.add _ r
  have hsub1 : ∀ r : List ℕ, (Coterm.starLoop b c).subtree (1 :: r) = c.subtree r := fun r ↦ by
    rw [congrArg (fun u ↦ u.subtree (1 :: r)) (Coterm.starLoop_eq b c)]
    exact subtree_op_cons_one SemiringOp.add _ r
  intro p q
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp heq
    cases p with
    | nil => rw [Coterm.starLoop_eq b c, Coterm.label_op_nil] at hp; cases hp
    | cons k p' =>
      have hlab := hp
      rw [Coterm.starLoop_eq b c] at hlab
      match k with
      | 0 =>
        rw [Coterm.label_op_cons_lt SemiringOp.add _ (by omega : 0 < 2)] at hlab
        change (Coterm.op SemiringOp.mul ![b, Coterm.starLoop b c]).label p' = _ at hlab
        cases p' with
        | nil =>
          rw [List.singleton_append, hsub0 [], Coterm.subtree_nil, hsub0 (0 :: q),
            subtree_op_cons_zero SemiringOp.mul _ q, Matrix.cons_val_zero] at heq
          have hblab : b.label q = some (.op 2 SemiringOp.mul) := by
            rw [← List.append_nil q, ← Coterm.label_subtree, heq, Coterm.label_op_nil]
          have hbcyc : b.subtree (q ++ 0 :: q) = b.subtree q := by
            conv_lhs =>
              rw [← Coterm.subtree_append, heq, subtree_op_cons_zero SemiringOp.mul _ q,
                Matrix.cons_val_zero]
          exact hb.2 q q hblab hbcyc
        | cons j r =>
          match j with
          | 0 =>
            rw [Coterm.label_op_cons_lt SemiringOp.mul _ (by omega : 0 < 2)] at hlab
            rw [List.cons_append, List.cons_append, hsub0, hsub0,
              subtree_op_cons_zero SemiringOp.mul _ r,
              subtree_op_cons_zero SemiringOp.mul _ (r ++ 0 :: q)] at heq
            exact hb.2 r q hlab heq
          | 1 =>
            rw [Coterm.label_op_cons_lt SemiringOp.mul _ (by omega : 1 < 2)] at hlab
            rw [List.cons_append, List.cons_append, hsub0, hsub0,
              subtree_op_cons_one SemiringOp.mul _ r,
              subtree_op_cons_one SemiringOp.mul _ (r ++ 0 :: q)] at heq
            exact ih r.length (by simp [← hlen]) r rfl hlab heq
          | j' + 2 =>
            rw [Coterm.label_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ j' + 2)] at hlab
            cases hlab
      | 1 =>
        rw [Coterm.label_op_cons_lt SemiringOp.add _ (by omega : 1 < 2)] at hlab
        rw [List.cons_append, hsub1, hsub1] at heq
        exact hc.2 p' q hlab heq
      | k' + 2 =>
        rw [Coterm.label_op_cons_of_ge SemiringOp.add _ (by omega : 2 ≤ k' + 2)] at hlab
        cases hlab

/-- One-step operator $u \mapsto 1 + t \cdot u$ for `Coterm.starTree`. -/
@[expose] def Coterm.starTreeStep {X : Type u} (t u : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  Coterm.op SemiringOp.add ![Coterm.op SemiringOp.one Fin.elim0, Coterm.op SemiringOp.mul ![t, u]]

@[simp]
theorem Coterm.starTreeStep_apply {X : Type u} (t u : Coterm SemiringOp X) :
    Coterm.starTreeStep t u =
      Coterm.op SemiringOp.add
        ![Coterm.op SemiringOp.one Fin.elim0, Coterm.op SemiringOp.mul ![t, u]] := rfl

/-- `Coterm.starTreeStep t` is $\omega$-continuous on `Coterm SemiringOp X`. -/
theorem Coterm.isOmegaContinuous_starTreeStep {X : Type u} (t : Coterm SemiringOp X) :
    Order.IsOmegaContinuous (Coterm.starTreeStep t) :=
  isOmegaContinuous_op_pair SemiringOp.add
    (fun _ ↦ Coterm.op SemiringOp.one Fin.elim0)
    (fun u ↦ Coterm.op SemiringOp.mul ![t, u])
    (Order.isOmegaContinuous_const _)
    (isOmegaContinuous_op_pair SemiringOp.mul (fun _ ↦ t) id
      (Order.isOmegaContinuous_const t) Order.IsOmegaContinuous.id)

/-- Explicit regular coterm unwinding of $u = 1 + t \cdot u$ (`Regalg.tex`, lines 621–623). -/
noncomputable def Coterm.starTree {X : Type u} (t : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starTreeStep t)).choose

/-- `Coterm.starTree t` is the supremum of `(Coterm.starTreeStep t)^[n] ⊥`. -/
theorem Coterm.monotoneTendsto_starTree {X : Type u} (t : Coterm SemiringOp X) :
    Order.MonotoneTendsto (fun n ↦ (Coterm.starTreeStep t)^[n] ⊥) (Coterm.starTree t) :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starTreeStep t)).choose_spec.1

/-- Fixpoint unwinding equation for `Coterm.starTree`: $u = 1 + t \cdot u$. -/
theorem Coterm.starTree_eq {X : Type u} (t : Coterm SemiringOp X) :
    Coterm.starTree t =
      Coterm.op SemiringOp.add
        ![Coterm.op SemiringOp.one Fin.elim0, Coterm.op SemiringOp.mul ![t, Coterm.starTree t]] :=
  ((Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_starTreeStep t)).choose_spec.2.1.1).symm

private theorem subtree_starTree_mem {X : Type u} (t : Coterm SemiringOp X) :
    ∀ p : List ℕ, (Coterm.starTree t).subtree p ∈
      ({Coterm.starTree t, Coterm.op SemiringOp.one Fin.elim0,
        Coterm.op SemiringOp.mul ![t, Coterm.starTree t], ⊥} :
        Set (Coterm SemiringOp X)) ∪ Set.range t.subtree := by
  intro p
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases p with
    | nil => rw [Coterm.subtree_nil]; exact Or.inl (Or.inl rfl)
    | cons k p' =>
      rw [congrArg (fun u ↦ u.subtree (k :: p')) (Coterm.starTree_eq t)]
      match k with
      | 0 =>
        rw [subtree_op_cons_zero SemiringOp.add _ p']
        cases p' with
        | nil => rw [Matrix.cons_val_zero, Coterm.subtree_nil]; simp
        | cons j _ =>
          rw [Matrix.cons_val_zero, Coterm.subtree_op_cons_of_ge SemiringOp.one _ (Nat.zero_le j)]
          simp
      | 1 =>
        rw [subtree_op_cons_one SemiringOp.add _ p', Matrix.cons_val_one, Matrix.cons_val_zero]
        cases p' with
        | nil => rw [Coterm.subtree_nil]; simp
        | cons j q =>
          match j with
          | 0 => rw [subtree_op_cons_zero SemiringOp.mul _ q]; exact Or.inr ⟨q, rfl⟩
          | 1 =>
            rw [subtree_op_cons_one SemiringOp.mul _ q]
            exact ih q.length (by simp [← hlen]) q rfl
          | j' + 2 =>
            rw [Coterm.subtree_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ j' + 2)]; simp
      | k' + 2 =>
        rw [Coterm.subtree_op_cons_of_ge SemiringOp.add _ (by omega : 2 ≤ k' + 2)]; simp

/-- `Coterm.starTree t` is regular whenever `t` is regular. -/
theorem Coterm.isRegular_starTree {X : Type u} {t : Coterm SemiringOp X}
    (ht : t.IsRegular) : (Coterm.starTree t).IsRegular :=
  (((((Set.finite_singleton _).insert _).insert _).insert _).union ht).subset
    (by rintro _ ⟨p, rfl⟩; exact subtree_starTree_mem t p)

/-- `Coterm.starTree t` is linear whenever `t` is linear. -/
theorem Coterm.isLinear_starTree {X : Type u} {t : Coterm SemiringOp X}
    (ht : t.IsLinear) : (Coterm.starTree t).IsLinear := by
  refine ⟨Coterm.isRegular_starTree ht.1, ?_⟩
  have hsub1 : ∀ r : List ℕ, (Coterm.starTree t).subtree (1 :: r) =
      (Coterm.op SemiringOp.mul ![t, Coterm.starTree t]).subtree r := fun r ↦ by
    rw [congrArg (fun u ↦ u.subtree (1 :: r)) (Coterm.starTree_eq t)]
    exact subtree_op_cons_one SemiringOp.add _ r
  intro p q
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro hp heq
    cases p with
    | nil => rw [Coterm.starTree_eq t, Coterm.label_op_nil] at hp; cases hp
    | cons k p' =>
      have hlab := hp; rw [Coterm.starTree_eq t] at hlab
      match k with
      | 0 =>
        rw [Coterm.label_op_cons_lt SemiringOp.add _ (by omega : 0 < 2)] at hlab
        change (Coterm.op SemiringOp.one Fin.elim0).label p' = _ at hlab
        cases p' with
        | nil => rw [Coterm.label_op_nil] at hlab; cases hlab
        | cons j _ =>
          rw [Coterm.label_op_cons_of_ge SemiringOp.one _ (Nat.zero_le j)] at hlab; cases hlab
      | 1 =>
        rw [Coterm.label_op_cons_lt SemiringOp.add _ (by omega : 1 < 2)] at hlab
        change (Coterm.op SemiringOp.mul ![t, Coterm.starTree t]).label p' = _ at hlab
        cases p' with
        | nil =>
          rw [List.singleton_append, hsub1 [], Coterm.subtree_nil, hsub1 (0 :: q),
            subtree_op_cons_zero SemiringOp.mul _ q, Matrix.cons_val_zero] at heq
          have htlab : t.label q = some (.op 2 SemiringOp.mul) := by
            rw [← List.append_nil q, ← Coterm.label_subtree, heq, Coterm.label_op_nil]
          have htcyc : t.subtree (q ++ 0 :: q) = t.subtree q := by
            conv_lhs =>
              rw [← Coterm.subtree_append, heq, subtree_op_cons_zero SemiringOp.mul _ q,
                Matrix.cons_val_zero]
          exact ht.2 q q htlab htcyc
        | cons j r =>
          match j with
          | 0 =>
            rw [Coterm.label_op_cons_lt SemiringOp.mul _ (by omega : 0 < 2)] at hlab
            rw [List.cons_append, List.cons_append, hsub1, hsub1,
              subtree_op_cons_zero SemiringOp.mul _ r,
              subtree_op_cons_zero SemiringOp.mul _ (r ++ 0 :: q)] at heq
            exact ht.2 r q hlab heq
          | 1 =>
            rw [Coterm.label_op_cons_lt SemiringOp.mul _ (by omega : 1 < 2)] at hlab
            rw [List.cons_append, List.cons_append, hsub1, hsub1,
              subtree_op_cons_one SemiringOp.mul _ r,
              subtree_op_cons_one SemiringOp.mul _ (r ++ 0 :: q)] at heq
            exact ih r.length (by simp [← hlen]) r rfl hlab heq
          | j' + 2 =>
            rw [Coterm.label_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ j' + 2)] at hlab
            cases hlab
      | k' + 2 =>
        rw [Coterm.label_op_cons_of_ge SemiringOp.add _ (by omega : 2 ≤ k' + 2)] at hlab; cases hlab

/-- Explicit linear coterm unwinding of $x = a \cdot y$, $y = b \cdot y + c$ (`Regalg.tex`, lines
625–643). -/
@[expose] noncomputable def Coterm.starContTree {X : Type u} (a b c : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  Coterm.op SemiringOp.mul ![a, Coterm.starLoop b c]

/-- Unfolding equation for `Coterm.starContTree`. -/
theorem Coterm.starContTree_eq {X : Type u} (a b c : Coterm SemiringOp X) :
    Coterm.starContTree a b c = Coterm.op SemiringOp.mul ![a, Coterm.starLoop b c] := rfl

/-- `Coterm.starContTree a b c` is linear whenever `a`, `b`, and `c` are linear. -/
theorem Coterm.isLinear_starContTree {X : Type u} {a b c : Coterm SemiringOp X}
    (ha : a.IsLinear) (hb : b.IsLinear) (hc : c.IsLinear) :
    (Coterm.starContTree a b c).IsLinear :=
  Coterm.isLinear_op SemiringOp.mul fun i ↦ by
    fin_cases i <;> [exact ha; exact Coterm.isLinear_starLoop hb hc]

/-- One-step operator $u \mapsto ((a \cdot u) \cdot b) + 1$ for `Coterm.anbnTree` (`Regalg.tex`,
lines 658–681). -/
@[expose] def Coterm.anbnStep {X : Type u} (a b : X) (u : Coterm SemiringOp X) :
    Coterm SemiringOp X :=
  Coterm.op SemiringOp.add
    ![Coterm.op SemiringOp.mul ![Coterm.op SemiringOp.mul ![Coterm.var a, u], Coterm.var b],
      Coterm.op SemiringOp.one Fin.elim0]

@[simp]
theorem Coterm.anbnStep_apply {X : Type u} (a b : X) (u : Coterm SemiringOp X) :
    Coterm.anbnStep a b u =
      Coterm.op SemiringOp.add
        ![Coterm.op SemiringOp.mul ![Coterm.op SemiringOp.mul ![Coterm.var a, u], Coterm.var b],
          Coterm.op SemiringOp.one Fin.elim0] := rfl

/-- `Coterm.anbnStep a b` is $\omega$-continuous on `Coterm SemiringOp X`. -/
theorem Coterm.isOmegaContinuous_anbnStep {X : Type u} (a b : X) :
    Order.IsOmegaContinuous (Coterm.anbnStep a b) :=
  isOmegaContinuous_op_pair SemiringOp.add
    (fun u ↦ Coterm.op SemiringOp.mul
      ![Coterm.op SemiringOp.mul ![Coterm.var a, u], Coterm.var b])
    (fun _ ↦ Coterm.op SemiringOp.one Fin.elim0)
    (isOmegaContinuous_op_pair SemiringOp.mul
      (fun u ↦ Coterm.op SemiringOp.mul ![Coterm.var a, u]) (fun _ ↦ Coterm.var b)
      (isOmegaContinuous_op_pair SemiringOp.mul (fun _ ↦ Coterm.var a) id
        (Order.isOmegaContinuous_const _) Order.IsOmegaContinuous.id)
      (Order.isOmegaContinuous_const _))
    (Order.isOmegaContinuous_const _)

/-- Explicit regular coterm unwinding of $x = (a \cdot x \cdot b) + 1$ (`Regalg.tex`, Example 6.4,
lines 658–681). -/
noncomputable def Coterm.anbnTree {X : Type u} (a b : X) : Coterm SemiringOp X :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_anbnStep a b)).choose

/-- `Coterm.anbnTree a b` is the supremum of `(Coterm.anbnStep a b)^[n] ⊥`. -/
theorem Coterm.monotoneTendsto_anbnTree {X : Type u} (a b : X) :
    Order.MonotoneTendsto (fun n ↦ (Coterm.anbnStep a b)^[n] ⊥) (Coterm.anbnTree a b) :=
  (Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_anbnStep a b)).choose_spec.1

/-- Fixpoint unwinding equation for `Coterm.anbnTree`: $x = ((a \cdot x) \cdot b) + 1$. -/
theorem Coterm.anbnTree_eq {X : Type u} (a b : X) :
    Coterm.anbnTree a b =
      Coterm.op SemiringOp.add
        ![Coterm.op SemiringOp.mul
            ![Coterm.op SemiringOp.mul ![Coterm.var a, Coterm.anbnTree a b], Coterm.var b],
          Coterm.op SemiringOp.one Fin.elim0] :=
  ((Order.exists_isLeast_fixedPoints_of_isOmegaContinuous
    (Coterm.isOmegaContinuous_anbnStep a b)).choose_spec.2.1.1).symm

private theorem subtree_anbnTree_mem {X : Type u} (a b : X) :
    ∀ p : List ℕ, (Coterm.anbnTree a b).subtree p ∈
      ({Coterm.anbnTree a b,
        Coterm.op SemiringOp.mul
          ![Coterm.op SemiringOp.mul ![Coterm.var a, Coterm.anbnTree a b], Coterm.var b],
        Coterm.op SemiringOp.mul ![Coterm.var a, Coterm.anbnTree a b],
        Coterm.var a, Coterm.var b, Coterm.op SemiringOp.one Fin.elim0, ⊥} :
        Set (Coterm SemiringOp X)) := by
  intro p
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    cases p with
    | nil => rw [Coterm.subtree_nil]; simp
    | cons k p' =>
      rw [congrArg (fun u ↦ u.subtree (k :: p')) (Coterm.anbnTree_eq a b)]
      match k with
      | 0 =>
        rw [subtree_op_cons_zero SemiringOp.add _ p', Matrix.cons_val_zero]
        cases p' with
        | nil => rw [Coterm.subtree_nil]; simp
        | cons j q =>
          match j with
          | 0 =>
            rw [subtree_op_cons_zero SemiringOp.mul _ q, Matrix.cons_val_zero]
            cases q with
            | nil => rw [Coterm.subtree_nil]; simp
            | cons l r =>
              match l with
              | 0 =>
                rw [subtree_op_cons_zero SemiringOp.mul _ r, Matrix.cons_val_zero]
                cases r with
                | nil => rw [Coterm.subtree_nil]; simp
                | cons _ _ => rw [Coterm.subtree_var_cons]; simp
              | 1 =>
                rw [subtree_op_cons_one SemiringOp.mul _ r]
                exact ih r.length (by simp [← hlen]; omega) r rfl
              | l' + 2 =>
                rw [Coterm.subtree_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ l' + 2)]; simp
          | 1 =>
            rw [subtree_op_cons_one SemiringOp.mul _ q, Matrix.cons_val_one, Matrix.cons_val_zero]
            cases q with
            | nil => rw [Coterm.subtree_nil]; simp
            | cons _ _ => rw [Coterm.subtree_var_cons]; simp
          | j' + 2 =>
            rw [Coterm.subtree_op_cons_of_ge SemiringOp.mul _ (by omega : 2 ≤ j' + 2)]; simp
      | 1 =>
        rw [subtree_op_cons_one SemiringOp.add _ p', Matrix.cons_val_one, Matrix.cons_val_zero]
        cases p' with
        | nil => rw [Coterm.subtree_nil]; simp
        | cons j _ => rw [Coterm.subtree_op_cons_of_ge SemiringOp.one _ (Nat.zero_le j)]; simp
      | k' + 2 =>
        rw [Coterm.subtree_op_cons_of_ge SemiringOp.add _ (by omega : 2 ≤ k' + 2)]; simp

/-- `Coterm.anbnTree a b` is a regular coterm (`Regalg.tex`, lines 664–681). -/
theorem Coterm.isRegular_anbnTree {X : Type u} (a b : X) :
    (Coterm.anbnTree a b).IsRegular :=
  (((((((Set.finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert _).subset
    (by rintro _ ⟨p, rfl⟩; exact subtree_anbnTree_mem a b p)

/-- `Coterm.anbnTree a b` is not linear: the cycle `[0] → [0, 0] → [0, 0, 1] → [0, 0, 1, 0]`
traverses the left child (`0`) of the multiplication node at `[0]`. -/
theorem Coterm.not_isLinear_anbnTree {X : Type u} (a b : X) :
    ¬ (Coterm.anbnTree a b).IsLinear := by
  intro hlin
  have h0 : (Coterm.anbnTree a b).subtree [0] =
      Coterm.op SemiringOp.mul
        ![Coterm.op SemiringOp.mul ![Coterm.var a, Coterm.anbnTree a b], Coterm.var b] := by
    rw [congrArg (fun u ↦ u.subtree [0]) (Coterm.anbnTree_eq a b)]
    exact Coterm.subtree_op_cons SemiringOp.add _ 0
  have h00 : (Coterm.anbnTree a b).subtree [0, 0] =
      Coterm.op SemiringOp.mul ![Coterm.var a, Coterm.anbnTree a b] := by
    rw [show ([0, 0] : List ℕ) = [0] ++ [0] from rfl, ← Coterm.subtree_append, h0]
    exact Coterm.subtree_op_cons SemiringOp.mul _ 0
  have h001 : (Coterm.anbnTree a b).subtree [0, 0, 1] = Coterm.anbnTree a b := by
    rw [show ([0, 0, 1] : List ℕ) = [0, 0] ++ [1] from rfl, ← Coterm.subtree_append, h00]
    exact Coterm.subtree_op_cons SemiringOp.mul _ 1
  exact hlin.2 [0] [1, 0]
    (by rw [← List.append_nil [0], ← Coterm.label_subtree, h0, Coterm.label_op_nil])
    (by rw [show ([0] ++ 0 :: [1, 0] : List ℕ) = [0, 0, 1] ++ [0] from rfl,
          ← Coterm.subtree_append, h001])

/-- Strict inclusion $\mathsf{LT} < \mathsf{RT}$ of linear coterms in regular coterms over
`SemiringSig`, witnessed by `Coterm.anbnTree () ()`. -/
theorem linearSemiringFamily_lt_regular :
    linearSemiringFamily < QuasiRegularFamily.regular SemiringSig := by
  refine lt_of_le_of_ne linearSemiringFamily_le_regular fun heq ↦ ?_
  have hmem : Coterm.anbnTree () () ∈ linearSemiringFamily.subalg Unit := by
    rw [heq]; exact Coterm.isRegular_anbnTree () ()
  exact Coterm.not_isLinear_anbnTree () () hmem

end Unwindings

/-! ### Evaluations in `CountableLanguage`, Star-Continuity, and Example 6.4 ($\{a^n b^n\}$) -/

section LanguageEvaluations

private theorem evalHom_isLUB_of_monotoneTendsto {A : Type v}
    [OrderedAlgebra SemiringSig A] [IsOmegaContinuousAlgebra SemiringSig A]
    {X : Type u} (ρ : X → A) {c : ℕ → Coterm SemiringOp X} {t : Coterm SemiringOp X}
    (ht : Order.MonotoneTendsto c t) :
    IsLUB (Set.range (fun n ↦ Coterm.evalHom (Sig := SemiringSig) ρ (c n)))
      (Coterm.evalHom (Sig := SemiringSig) ρ t) := by
  have h := (Coterm.evalHom (Sig := SemiringSig) ρ).map_isLUB'
    (Set.range_nonempty c) (Set.countable_range c)
    (ht.monotone.directed_le.directedOn_range) ht.isLUB
  rwa [← Set.range_comp] at h

private theorem countableLanguage_coe_eq_iSup_of_isLUB {X : Type u}
    {c : ℕ → CountableLanguage X} {u : CountableLanguage X}
    (hu : IsLUB (Set.range c) u) : u.1 = ⨆ n : ℕ, (c n).1 := by
  apply le_antisymm
  · let L : Language X := ⨆ n : ℕ, (c n).1
    have hcnt : Set.Countable { w : List X | w ∈ L } := by
      have hset : { w : List X | w ∈ L } = ⋃ n : ℕ, { w : List X | w ∈ (c n).1 } :=
        Set.ext fun w ↦ by simp [L, Language.mem_iSup]
      rw [hset]
      exact Set.countable_iUnion fun n ↦ (c n).2
    exact hu.2 (by rintro _ ⟨n, rfl⟩; exact le_iSup (fun m ↦ (c m).1) n :
      ⟨L, hcnt⟩ ∈ upperBounds (Set.range c))
  · exact iSup_le fun n ↦ hu.1 ⟨n, rfl⟩

private theorem evalL_op_one {X : Type u} {Y : Type v} (ρ : X → CountableLanguage Y)
    (a : Fin 0 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.op SemiringOp.one a)).1 = 1 :=
  congrArg Subtype.val ((Coterm.evalHom (Sig := SemiringSig) ρ).map_op SemiringOp.one a)

private theorem evalL_op_add {X : Type u} {Y : Type v} (ρ : X → CountableLanguage Y)
    (a : Fin 2 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.op SemiringOp.add a)).1 =
      (Coterm.evalHom (Sig := SemiringSig) ρ (a 0)).1 +
        (Coterm.evalHom (Sig := SemiringSig) ρ (a 1)).1 :=
  congrArg Subtype.val ((Coterm.evalHom (Sig := SemiringSig) ρ).map_op SemiringOp.add a)

private theorem evalL_op_mul {X : Type u} {Y : Type v} (ρ : X → CountableLanguage Y)
    (a : Fin 2 → Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.op SemiringOp.mul a)).1 =
      (Coterm.evalHom (Sig := SemiringSig) ρ (a 0)).1 *
        (Coterm.evalHom (Sig := SemiringSig) ρ (a 1)).1 :=
  congrArg Subtype.val ((Coterm.evalHom (Sig := SemiringSig) ρ).map_op SemiringOp.mul a)

/-- Evaluation of `Coterm.starTree t` in `CountableLanguage` yields the Kleene star `∗`. -/
theorem evalHom_starTree_countableLanguage {X : Type u} {Y : Type v}
    (ρ : X → CountableLanguage Y) (t : Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.starTree t)).1 =
      (Coterm.evalHom (Sig := SemiringSig) ρ t).1∗ := by
  let e := Coterm.evalHom (Sig := SemiringSig) ρ
  let L : Language Y := (e t).1
  let c : ℕ → Coterm SemiringOp X := fun n ↦ (Coterm.starTreeStep t)^[n] ⊥
  have hEq : (e (Coterm.starTree t)).1 = ⨆ n : ℕ, (e (c n)).1 :=
    countableLanguage_coe_eq_iSup_of_isLUB
      (evalHom_isLUB_of_monotoneTendsto ρ (Coterm.monotoneTendsto_starTree t))
  have hstep : ∀ n : ℕ, (e (c (n + 1))).1 = 1 + L * (e (c n)).1 := fun n ↦ by
    dsimp only [c]; rw [Function.iterate_succ_apply', Coterm.starTreeStep_apply]
    change (Coterm.evalHom (Sig := SemiringSig) ρ _).1 = _
    rw [evalL_op_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      evalL_op_one, evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hEq, Language.kstar_eq_iSup_pow]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    induction n with
    | zero => change (e ⊥).1 ≤ _; rw [e.map_bot]; exact bot_le
    | succ n ih =>
      rw [← Language.kstar_eq_iSup_pow] at ih
      rw [hstep n, ← Language.kstar_eq_iSup_pow]
      calc 1 + L * (e (c n)).1
          ≤ 1 + L * L∗ := add_le_add le_rfl (mul_le_mul' le_rfl ih)
        _ = L∗ := Language.one_add_self_mul_kstar_eq_kstar L
  · refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    induction n with
    | zero => rw [pow_zero, hstep 0]; exact fun _ hw ↦ Or.inl hw
    | succ n ih => rw [pow_succ', hstep (n + 1)]; exact fun _ hw ↦ Or.inr (mul_le_mul' le_rfl ih hw)

/-- Evaluation of `Coterm.starLoop b c` in `CountableLanguage` yields $b^* \cdot c$. -/
theorem evalHom_starLoop_countableLanguage {X : Type u} {Y : Type v}
    (ρ : X → CountableLanguage Y) (b c : Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.starLoop b c)).1 =
      (Coterm.evalHom (Sig := SemiringSig) ρ b).1∗ *
        (Coterm.evalHom (Sig := SemiringSig) ρ c).1 := by
  let e := Coterm.evalHom (Sig := SemiringSig) ρ
  let Lb : Language Y := (e b).1
  let Lc : Language Y := (e c).1
  let ch : ℕ → Coterm SemiringOp X := fun n ↦ (Coterm.starLoopStep b c)^[n] ⊥
  have hEq : (e (Coterm.starLoop b c)).1 = ⨆ n : ℕ, (e (ch n)).1 :=
    countableLanguage_coe_eq_iSup_of_isLUB
      (evalHom_isLUB_of_monotoneTendsto ρ (Coterm.monotoneTendsto_starLoop b c))
  have hstep : ∀ n : ℕ, (e (ch (n + 1))).1 = Lb * (e (ch n)).1 + Lc := fun n ↦ by
    dsimp only [ch]; rw [Function.iterate_succ_apply', Coterm.starLoopStep_apply]
    change (Coterm.evalHom (Sig := SemiringSig) ρ _).1 = _
    rw [evalL_op_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hEq, Language.kstar_eq_iSup_pow, Language.iSup_mul]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    induction n with
    | zero => change (e ⊥).1 ≤ _; rw [e.map_bot]; exact bot_le
    | succ n ih =>
      rw [← Language.iSup_mul, ← Language.kstar_eq_iSup_pow] at ih
      rw [hstep n, ← Language.iSup_mul, ← Language.kstar_eq_iSup_pow]
      calc Lb * (e (ch n)).1 + Lc
          ≤ Lb * (Lb∗ * Lc) + Lc := add_le_add (mul_le_mul' le_rfl ih) le_rfl
        _ = (1 + Lb * Lb∗) * Lc := by rw [add_mul, one_mul, mul_assoc, add_comm]
        _ = Lb∗ * Lc := by rw [Language.one_add_self_mul_kstar_eq_kstar]
  · refine iSup_le fun n ↦ le_iSup_of_le (n + 1) ?_
    induction n with
    | zero => rw [pow_zero, one_mul, hstep 0]; exact fun _ hw ↦ Or.inr hw
    | succ n ih =>
      rw [pow_succ', mul_assoc, hstep (n + 1)]
      exact fun _ hw ↦ Or.inl (mul_le_mul' le_rfl ih hw)

/-- Evaluation of the star-continuity coterm `Coterm.starContTree a b c` (`Regalg.tex`, lines
625–643) in `CountableLanguage` yields $a \cdot b^* \cdot c$. -/
theorem evalHom_starContTree_countableLanguage {X : Type u} {Y : Type v}
    (ρ : X → CountableLanguage Y) (a b c : Coterm SemiringOp X) :
    (Coterm.evalHom (Sig := SemiringSig) ρ (Coterm.starContTree a b c)).1 =
      (Coterm.evalHom (Sig := SemiringSig) ρ a).1 *
        (Coterm.evalHom (Sig := SemiringSig) ρ b).1∗ *
        (Coterm.evalHom (Sig := SemiringSig) ρ c).1 := by
  rw [Coterm.starContTree_eq, evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, evalHom_starLoop_countableLanguage ρ b c, mul_assoc]

/-- Star-continuity identity in `Language X` (`Regalg.tex`, lines 624–627): $a b^* c$ is the
least upper bound of $\{a b^n c \mid n \ge 0\}$. -/
theorem isLUB_starCont_language {X : Type u} (a b c : Language X) :
    IsLUB { y : Language X | ∃ n : ℕ, y = a * b ^ n * c } (a * b∗ * c) := by
  refine ⟨by rintro _ ⟨n, rfl⟩; rw [Language.kstar_eq_iSup_pow]
             exact mul_le_mul' (mul_le_mul' le_rfl (le_iSup (fun m ↦ b ^ m) n)) le_rfl,
    fun u hu ↦ by
      rw [Language.kstar_eq_iSup_pow, Language.mul_iSup, Language.iSup_mul]
      exact iSup_le fun n ↦ hu ⟨n, rfl⟩⟩

/-- Star-continuity in `CountableLanguage X` (`Regalg.tex`, lines 624–644): the evaluation of
`Coterm.starContTree (.var a) (.var b) (.var c)` is the least upper bound of
$\{a b^n c \mid n \ge 0\}$. -/
theorem isLUB_starContTree_countableLanguage {X : Type u} (a b c : CountableLanguage X) :
    IsLUB { y : CountableLanguage X | ∃ n : ℕ, y.1 = a.1 * b.1 ^ n * c.1 }
      (Coterm.evalHom (Sig := SemiringSig) _root_.id
        (Coterm.starContTree (.var a) (.var b) (.var c))) := by
  have heval : (Coterm.evalHom (Sig := SemiringSig) _root_.id
      (Coterm.starContTree (.var a) (.var b) (.var c))).1 = a.1 * b.1∗ * c.1 := by
    rw [evalHom_starContTree_countableLanguage]
    have ha := Coterm.evalHom_var (Sig := SemiringSig)
      (ρ := (_root_.id : CountableLanguage X → _)) a
    have hb := Coterm.evalHom_var (Sig := SemiringSig)
      (ρ := (_root_.id : CountableLanguage X → _)) b
    have hc := Coterm.evalHom_var (Sig := SemiringSig)
      (ρ := (_root_.id : CountableLanguage X → _)) c
    rw [ha, hb, hc]; rfl
  have hpow : ∀ n : ℕ, ∃ y : CountableLanguage X, y.1 = a.1 * b.1 ^ n * c.1 := fun n ↦ by
    have hb : ∀ m : ℕ, ∃ z : CountableLanguage X, z.1 = b.1 ^ m := fun m ↦ by
      induction m with
      | zero => exact ⟨1, by simp⟩
      | succ m ih => obtain ⟨z, hz⟩ := ih; exact ⟨b * z, by simp [pow_succ', hz]⟩
    obtain ⟨z, hz⟩ := hb n; exact ⟨a * z * c, by simp [hz]⟩
  refine ⟨by rintro y ⟨n, hy⟩; change y.1 ≤ _; rw [heval, hy]
             exact (isLUB_starCont_language a.1 b.1 c.1).1 ⟨n, rfl⟩,
    fun u hu ↦ by
      change _ ≤ u.1; rw [heval]
      apply (isLUB_starCont_language a.1 b.1 c.1).2
      rintro _ ⟨n, rfl⟩; obtain ⟨y, hy⟩ := hpow n; exact hy ▸ hu ⟨n, hy⟩⟩

/-- The context-free language $\{a^n b^n \mid n \ge 0\} \subseteq X^*$ (`Regalg.tex`, Example 6.4,
lines 658–660). -/
@[expose] def anbnLanguage {X : Type u} (a b : X) : Language X :=
  { w : List X | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b }

/-- **Example 6.4 (`Regalg.tex`, lines 658–681)**: evaluating `Coterm.anbnTree a b` in
`CountableLanguage X` produces $\{a^n b^n \mid n \ge 0\}$. -/
theorem evalHom_anbnTree_countableLanguage {X : Type u} (a b : X) :
    (Coterm.evalHom (Sig := SemiringSig) singletonWordLang (Coterm.anbnTree a b)).1 =
      anbnLanguage a b := by
  let e := Coterm.evalHom (Sig := SemiringSig) (singletonWordLang (X := X))
  let ch : ℕ → Coterm SemiringOp X := fun n ↦ (Coterm.anbnStep a b)^[n] ⊥
  have hEq : (e (Coterm.anbnTree a b)).1 = ⨆ n : ℕ, (e (ch n)).1 :=
    countableLanguage_coe_eq_iSup_of_isLUB
      (evalHom_isLUB_of_monotoneTendsto singletonWordLang (Coterm.monotoneTendsto_anbnTree a b))
  have ha : (e (.var a)).1 = {[a]} :=
    congrArg Subtype.val (Coterm.evalHom_var (Sig := SemiringSig) singletonWordLang a)
  have hb : (e (.var b)).1 = {[b]} :=
    congrArg Subtype.val (Coterm.evalHom_var (Sig := SemiringSig) singletonWordLang b)
  have hstep : ∀ n : ℕ,
      (e (ch (n + 1))).1 = ({[a]} : Language X) * (e (ch n)).1 * {[b]} + 1 := fun n ↦ by
    dsimp only [ch]; rw [Function.iterate_succ_apply', Coterm.anbnStep_apply]
    change (Coterm.evalHom (Sig := SemiringSig) singletonWordLang _).1 = _
    rw [evalL_op_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      evalL_op_one, evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      evalL_op_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, ha, hb]
  have hiter : ∀ (n : ℕ) (w : List X),
      w ∈ (e (ch n)).1 ↔ ∃ k < n, w = List.replicate k a ++ List.replicate k b := by
    intro n
    induction n with
    | zero =>
      intro w; change w ∈ (e ⊥).1 ↔ _; rw [e.map_bot]
      exact ⟨fun hw ↦ False.elim (Language.notMem_zero w hw),
        fun ⟨k, hk, _⟩ ↦ False.elim (Nat.not_lt_zero k hk)⟩
    | succ n ih =>
      intro w
      rw [hstep n, Language.mem_add, Language.mem_one, Language.mem_mul]
      constructor
      · rintro (⟨u, hu, v, hv, rfl⟩ | rfl)
        · rw [Language.mem_mul] at hu
          rcases hu with ⟨x, hx, y, hy, rfl⟩
          change x ∈ ({[a]} : Set (List X)) at hx
          change v ∈ ({[b]} : Set (List X)) at hv
          rw [Set.mem_singleton_iff] at hx hv
          subst hx; subst hv
          obtain ⟨k, hk, rfl⟩ := (ih y).mp hy
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']; simp [List.append_assoc]
        · exact ⟨0, Nat.zero_lt_succ n, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        cases k with
        | zero => exact Or.inr rfl
        | succ k =>
          left
          refine ⟨[a] ++ (List.replicate k a ++ List.replicate k b),
            Language.append_mem_mul rfl ((ih _).mpr ⟨k, Nat.lt_of_succ_lt_succ hk, rfl⟩),
            [b], rfl, ?_⟩
          rw [List.replicate_succ, List.replicate_succ']; simp [List.append_assoc]
  ext w; rw [hEq, Language.mem_iSup]
  exact ⟨fun ⟨n, hw⟩ ↦ let ⟨k, _, hk⟩ := (hiter n w).mp hw; ⟨k, hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k + 1, (hiter (k + 1) w).mpr ⟨k, Nat.lt_succ_self k, hk⟩⟩⟩

/-- The $\{a^n b^n\}$ language denoted by `Coterm.anbnTree a b` belongs to
`contextFreeLanguageSubalgebra X` (`Regalg.tex`, Example 6.4, lines 658–681). -/
theorem anbnTree_mem_contextFreeLanguageSubalgebra {X : Type} (a b : X) :
    Coterm.evalHom (Sig := SemiringSig) singletonWordLang (Coterm.anbnTree a b) ∈
      contextFreeLanguageSubalgebra X := by
  change _ ∈ deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig) singletonWordLang
  rw [mem_deltaImageSubalgebra_iff]
  exact ⟨⟨Coterm.anbnTree a b, Coterm.isRegular_anbnTree a b⟩, rfl⟩

end LanguageEvaluations

end Papers.arxiv_1612_02106
