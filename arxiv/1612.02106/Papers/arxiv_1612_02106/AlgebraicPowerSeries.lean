module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zoltán Ésik and Dexter Kozen, "On Free ω-Continuous and Regular Ordered Algebras",
arXiv:1612.02106, https://arxiv.org/abs/1612.02106 (LMCS Vol. 15, Issue 4, 2019,
DOI: 10.23638/LMCS-15(4:4)2019). Original paper copyright (c) 2016-2019 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1612_02106.PowerSeriesExamples

/-!
# Algebraic Formal Power Series via Finite Polynomial Systems (Example 6.1)

This module gives an independent characterization of the semiring
$\mathbb{N}_\infty^{\mathrm{alg}}\langle\langle X^* \rangle\rangle$ of algebraic formal power
series over $\mathbb{N}_\infty$ from Example 6.1 of Zoltán Ésik and Dexter Kozen, "On Free
$\omega$-Continuous and Regular Ordered Algebras" (`arXiv:1612.02106v5`,
`Regalg.tex`, lines 583–595):

1. **Finite algebraic systems and least fixpoints (`AlgPowerSystem`, `AlgPowerSystem.step`,
   `AlgPowerSystem.leastFixpoint`, `AlgPowerSystem.leastFixpoint_eq`,
   `AlgPowerSystem.leastFixpoint_le`)**: finite systems of polynomial equations
   $x_i = P_i(x_1, \dots, x_k)$ over $X$ in `CountablePowerSeries X`, together with their
   Kleene least fixpoint solution.
2. **Algebraic power series subalgebra (`IsAlgebraicPowerSeries`,
   `algSystemPowerSeriesSubalgebra`)**: the ordered `SemiringSig`-subalgebra of
   `CountablePowerSeries X` consisting of components of least solutions of finite algebraic
   equation systems.
3. **Coincidence with regular coterm images
   (`mem_algSystemPowerSeriesSubalgebra_iff_mem_deltaImage`,
   `algSystemPowerSeriesSubalgebra_eq_algebraicPowerSeriesSubalgebra`)**: a countable-support
   power series is algebraic (component of the least solution of a finite polynomial system) if
   and only if it is the evaluation of a regular coterm in `QuasiRegularFamily.regular SemiringSig`.

All results are proved under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1612_02106

universe u

private local instance instOrderedAlgebraCotermSemiringOpAlg (X : Type u) :
    OrderedAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instOrderedAlgebra (Sig := SemiringSig)

private local instance instIsOmegaChainCompleteCotermSemiringOpAlg (X : Type u) :
    Order.IsOmegaChainComplete (Coterm SemiringOp X) :=
  Coterm.instIsOmegaChainComplete (Sig := SemiringSig)

private local instance instIsOmegaContinuousAlgebraCotermSemiringOpAlg (X : Type u) :
    IsOmegaContinuousAlgebra SemiringSig (Coterm SemiringOp X) :=
  Coterm.instIsOmegaContinuousAlgebra (Sig := SemiringSig)

/-! ### General Chain-Continuity Helper -/

private theorem isLUB_eval_chain {A : Type*} [OrderedAlgebra SemiringSig A]
    [IsOmegaContinuousAlgebra SemiringSig A] {X : Type u} {k : ℕ} (ρ : X → A)
    {c : ℕ → Fin k → A} (hc : Monotone c) {u : Fin k → A}
    (hu : ∀ j, IsLUB (Set.range fun d ↦ c d j) (u j))
    (t : PartialTerm SemiringSig (X ⊕ Fin k)) :
    IsLUB (Set.range fun d ↦ t.eval (Sum.elim ρ (c d))) (t.eval (Sum.elim ρ u)) := by
  induction t with
  | bot =>
    refine ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun w hw ↦ hw ⟨0, rfl⟩⟩
  | var z =>
    cases z with
    | inl x => refine ⟨by rintro _ ⟨_, rfl⟩; exact le_rfl, fun w hw ↦ hw ⟨0, rfl⟩⟩
    | inr j => exact hu j
  | @op n f args ih =>
    let D : Fin n → Set A := fun m ↦ Set.range fun d ↦ (args m).eval (Sum.elim ρ (c d))
    have hmono : ∀ m, Monotone fun d ↦ (args m).eval (Sum.elim ρ (c d)) := fun m d₁ d₂ hd ↦
      PartialTerm.eval_mono_env (fun z ↦ by
        cases z with | inl _ => exact le_rfl | inr j => exact hc hd j) (args m)
    have hdir : ∀ m, DirectedOn (· ≤ ·) (D m) := fun m ↦ by
      rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
      exact ⟨(args m).eval (Sum.elim ρ (c (max d₁ d₂))), ⟨max d₁ d₂, rfl⟩,
        hmono m (le_max_left d₁ d₂), hmono m (le_max_right d₁ d₂)⟩
    have hop := IsOmegaContinuousAlgebra.map_op_isLUB (Sig := SemiringSig) f D
      (fun m ↦ ⟨_, 0, rfl⟩) (fun m ↦ Set.countable_range _) hdir
      (fun m ↦ (args m).eval (Sum.elim ρ u)) ih
    refine ⟨by
        rintro _ ⟨d, rfl⟩
        exact OrderedAlgebra.op_mono f fun m ↦ (ih m).1 ⟨d, rfl⟩,
      fun w hw ↦ hop.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    choose idx hidx using ha
    let N : ℕ := Finset.univ.sup idx
    have hle : OrderedAlgebra.op f a ≤
        OrderedAlgebra.op f (fun m ↦ (args m).eval (Sum.elim ρ (c N))) :=
      OrderedAlgebra.op_mono f fun m ↦ by
        rw [← hidx m]
        exact hmono m (Finset.le_sup (f := idx) (Finset.mem_univ m))
    exact hle.trans (hw ⟨N, rfl⟩)

private theorem isLUB_range_succ_of_bot {A : Type*} [OrderedAlgebra SemiringSig A]
    {c : ℕ → A} (h0 : c 0 = ⊥) {u : A} (hu : IsLUB (Set.range c) u) :
    IsLUB (Set.range fun d ↦ c (d + 1)) u := by
  refine ⟨by rintro _ ⟨d, rfl⟩; exact hu.1 ⟨d + 1, rfl⟩, fun w hw ↦ hu.2 ?_⟩
  rintro _ ⟨d, rfl⟩
  cases d with
  | zero => rw [h0]; exact bot_le
  | succ d => exact hw ⟨d, rfl⟩

/-! ### Finite Algebraic Power Series Systems and Least Fixpoints -/

/-- A finite polynomial (algebraic) equation system $x_i = P_i(x_1, \dots, x_k)$ over generator
alphabet $X$ in the semiring signature `SemiringSig`. -/
abbrev AlgPowerSystem (X : Type u) (k : ℕ) : Type u :=
  Fin k → PartialTerm SemiringSig (X ⊕ Fin k)

namespace AlgPowerSystem

/-- One-step evaluation operator of an algebraic system `sys` on tuples of countable-support
power series over $X$. -/
noncomputable def step {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (v : Fin k → CountablePowerSeries X) : Fin k → CountablePowerSeries X :=
  fun i ↦ (sys i).eval (Sum.elim singletonSeries v)

@[simp, grind =]
theorem step_apply {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (v : Fin k → CountablePowerSeries X) (i : Fin k) :
    step sys v i = (sys i).eval (Sum.elim singletonSeries v) := by
  rw [step]

/-- The one-step operator `AlgPowerSystem.step sys` is monotone. -/
theorem monotone_step {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Monotone (step sys) := by
  intro v₁ v₂ hv i
  exact PartialTerm.eval_mono_env
    (fun z ↦ by cases z with | inl _ => exact le_rfl | inr j => exact hv j) (sys i)

private theorem step_iter_mono {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Monotone (fun d : ℕ ↦ (step sys)^[d] ⊥) :=
  monotone_nat_of_le_succ fun d ↦ by
    induction d with
    | zero => intro i w; exact bot_le
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact monotone_step sys ih

/-- Least fixpoint solution of a finite algebraic power series system `sys`, obtained as the
pointwise supremum of the Kleene approximants `(step sys)^[d] ⊥`. -/
noncomputable def leastFixpoint {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Fin k → CountablePowerSeries X :=
  fun i ↦
    ⟨⟨fun w ↦ ⨆ d : ℕ, ((step sys)^[d] ⊥ i).1 w⟩, by
      refine (Set.countable_iUnion fun d : ℕ ↦ ((step sys)^[d] ⊥ i).2).mono fun w hw ↦ ?_
      change (⨆ d : ℕ, ((step sys)^[d] ⊥ i).1 w) ≠ 0 at hw
      by_contra hnot
      apply hw
      refine le_antisymm (iSup_le fun d ↦ ?_) bot_le
      by_contra hne
      exact hnot (Set.mem_iUnion.mpr ⟨d, ne_of_gt (lt_of_not_ge hne)⟩)⟩

@[simp, grind =]
theorem leastFixpoint_apply {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (i : Fin k) (w : List X) :
    (leastFixpoint sys i).1 w = ⨆ d : ℕ, ((step sys)^[d] ⊥ i).1 w := by
  rw [leastFixpoint]; rfl

/-- Each component `leastFixpoint sys i` is the least upper bound of its Kleene approximants. -/
theorem isLUB_leastFixpoint {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) (i : Fin k) :
    IsLUB (Set.range fun d : ℕ ↦ (step sys)^[d] ⊥ i) (leastFixpoint sys i) :=
  ⟨by rintro _ ⟨d, rfl⟩ w; exact le_iSup (fun n ↦ ((step sys)^[n] ⊥ i).1 w) d,
   fun _ hg w ↦ iSup_le fun d ↦ hg ⟨d, rfl⟩ w⟩

/-- `AlgPowerSystem.leastFixpoint sys` is a fixpoint of `AlgPowerSystem.step sys`. -/
theorem leastFixpoint_eq {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    step sys (leastFixpoint sys) = leastFixpoint sys := by
  funext i
  have hchain := isLUB_eval_chain (A := CountablePowerSeries X) singletonSeries
    (step_iter_mono sys) (isLUB_leastFixpoint sys) (sys i)
  have hrange :
      (Set.range fun d : ℕ ↦ (sys i).eval (Sum.elim singletonSeries ((step sys)^[d] ⊥))) =
        Set.range fun d : ℕ ↦ (step sys)^[d + 1] ⊥ i := by
    ext f; simp only [Set.mem_range, Function.iterate_succ_apply', step_apply]
  rw [hrange] at hchain
  exact hchain.unique (isLUB_range_succ_of_bot rfl (isLUB_leastFixpoint sys i))

/-- `AlgPowerSystem.leastFixpoint sys` is below every pre-fixpoint `y` of `step sys`. -/
theorem leastFixpoint_le {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    {y : Fin k → CountablePowerSeries X} (hy : step sys y ≤ y) :
    leastFixpoint sys ≤ y := by
  have hiter : ∀ d : ℕ, (step sys)^[d] ⊥ ≤ y := fun d ↦ by
    induction d with
    | zero => intro i w; exact bot_le
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (monotone_step sys ih).trans hy
  intro i
  exact (isLUB_leastFixpoint sys i).2 (by rintro _ ⟨d, rfl⟩; exact hiter d i)

private theorem leastFixpoint_subsystem {X : Type u} {k₁ k : ℕ}
    {sys₁ : AlgPowerSystem X k₁} {sys : AlgPowerSystem X k}
    (e : Fin k₁ → Fin k) (he : ∀ j, sys (e j) = (sys₁ j).map (Sum.map id e)) (j : Fin k₁) :
    leastFixpoint sys (e j) = leastFixpoint sys₁ j := by
  have hiter : ∀ d (m : Fin k₁), (step sys)^[d] ⊥ (e m) = (step sys₁)^[d] ⊥ m := fun d ↦ by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro m
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_apply, step_apply,
        he m, PartialTerm.eval_map]
      congr 1; funext z
      cases z with
      | inl _ => rfl
      | inr r => exact ih r
  apply Subtype.ext; ext w
  simp only [leastFixpoint_apply, hiter]

end AlgPowerSystem

/-! ### Algebraic Power Series Subalgebra -/

/-- A countable-support power series $f \in \mathbb{N}_\infty\langle\langle X^* \rangle\rangle$
is *algebraic* if it occurs as a component of the least fixpoint solution of some finite
polynomial equation system over $X$ (`Regalg.tex`, Example 6.1, lines 583–595). -/
def IsAlgebraicPowerSeries {X : Type u} (f : CountablePowerSeries X) : Prop :=
  ∃ (k : ℕ) (sys : AlgPowerSystem X k) (i : Fin k), f = AlgPowerSystem.leastFixpoint sys i

/-- Definitional unfolding of `IsAlgebraicPowerSeries`. -/
theorem isAlgebraicPowerSeries_def {X : Type u} (f : CountablePowerSeries X) :
    IsAlgebraicPowerSeries f ↔
      ∃ (k : ℕ) (sys : AlgPowerSystem X k) (i : Fin k), f = AlgPowerSystem.leastFixpoint sys i :=
  Iff.rfl

private theorem isAlgebraicPowerSeries_nullary {X : Type u} (f : SemiringOp 0) :
    IsAlgebraicPowerSeries (OrderedAlgebra.op (Sig := SemiringSig) f
      (Fin.elim0 : Fin 0 → CountablePowerSeries X)) := by
  let sys : AlgPowerSystem X 1 := fun _ ↦ .op f Fin.elim0
  refine ⟨1, sys, 0, ?_⟩
  have heq := congrFun (AlgPowerSystem.leastFixpoint_eq sys) 0
  rw [← heq, AlgPowerSystem.step_apply]
  change OrderedAlgebra.op f Fin.elim0 = OrderedAlgebra.op f _
  congr 1; funext i; exact i.elim0

private theorem isAlgebraicPowerSeries_binary {X : Type u} (f : SemiringOp 2)
    {a : Fin 2 → CountablePowerSeries X} (ha : ∀ m, IsAlgebraicPowerSeries (a m)) :
    IsAlgebraicPowerSeries (OrderedAlgebra.op (Sig := SemiringSig) f a) := by
  obtain ⟨k₁, sys₁, i₁, h₁⟩ := ha 0
  obtain ⟨k₂, sys₂, i₂, h₂⟩ := ha 1
  let e₁ : Fin k₁ → Fin (k₁ + k₂ + 1) := fun j ↦ ⟨j.val, by omega⟩
  let e₂ : Fin k₂ → Fin (k₁ + k₂ + 1) := fun j ↦ ⟨k₁ + j.val, by omega⟩
  let last : Fin (k₁ + k₂ + 1) := ⟨k₁ + k₂, by omega⟩
  let sys : AlgPowerSystem X (k₁ + k₂ + 1) := fun j ↦
    if hlt₁ : j.val < k₁ then
      (sys₁ ⟨j.val, hlt₁⟩).map (Sum.map id e₁)
    else if hlt₂ : j.val < k₁ + k₂ then
      (sys₂ ⟨j.val - k₁, by omega⟩).map (Sum.map id e₂)
    else
      .op f (fun m : Fin 2 ↦ if m.val = 0 then .var (.inr (e₁ i₁)) else .var (.inr (e₂ i₂)))
  have hsub₁ : ∀ j : Fin k₁, sys (e₁ j) = (sys₁ j).map (Sum.map id e₁) := fun j ↦ by
    simp [sys, e₁, j.isLt]
  have hsub₂ : ∀ j : Fin k₂, sys (e₂ j) = (sys₂ j).map (Sum.map id e₂) := fun j ↦ by
    have hnot : ¬ k₁ + j.val < k₁ := by omega
    have hlt : k₁ + j.val < k₁ + k₂ := by omega
    simp [sys, e₂, hnot, hlt]
  have hlast : sys last =
      .op f (fun m : Fin 2 ↦ if m.val = 0 then .var (.inr (e₁ i₁)) else .var (.inr (e₂ i₂))) := by
    have h1 : ¬ k₁ + k₂ < k₁ := by omega
    simp [sys, last, h1]
  refine ⟨k₁ + k₂ + 1, sys, last, ?_⟩
  have heq := congrFun (AlgPowerSystem.leastFixpoint_eq sys) last
  rw [← heq, AlgPowerSystem.step_apply, hlast, PartialTerm.eval_op]
  congr 1; funext m
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, PartialTerm.eval_var, Sum.elim_inr]
    rw [h₁, AlgPowerSystem.leastFixpoint_subsystem e₁ hsub₁ i₁]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, PartialTerm.eval_var, Sum.elim_inr]
    rw [h₂, AlgPowerSystem.leastFixpoint_subsystem e₂ hsub₂ i₂]

/-- The ordered `SemiringSig`-subalgebra of `CountablePowerSeries X` consisting of algebraic power
series (components of least solutions of finite algebraic systems). -/
noncomputable def algSystemPowerSeriesSubalgebra (X : Type) :
    OrderedSubalgebra SemiringSig (CountablePowerSeries X) where
  carrier := { f | IsAlgebraicPowerSeries f }
  bot_mem' := by
    have h0 : (⊥ : CountablePowerSeries X) =
        OrderedAlgebra.op (Sig := SemiringSig) SemiringOp.zero Fin.elim0 :=
      Subtype.ext rfl
    rw [h0]
    exact isAlgebraicPowerSeries_nullary SemiringOp.zero
  op_mem' f a ha := by
    cases f with
    | zero =>
      have h : a = Fin.elim0 := funext fun i ↦ i.elim0
      rw [h]; exact isAlgebraicPowerSeries_nullary SemiringOp.zero
    | one =>
      have h : a = Fin.elim0 := funext fun i ↦ i.elim0
      rw [h]; exact isAlgebraicPowerSeries_nullary SemiringOp.one
    | add => exact isAlgebraicPowerSeries_binary SemiringOp.add ha
    | mul => exact isAlgebraicPowerSeries_binary SemiringOp.mul ha

@[simp, grind =]
theorem mem_algSystemPowerSeriesSubalgebra_iff {X : Type} {f : CountablePowerSeries X} :
    f ∈ algSystemPowerSeriesSubalgebra X ↔ IsAlgebraicPowerSeries f := Iff.rfl

/-! ### Equivalence with Regular Coterm Images (`Example 6.1`) -/

section RegularEquivalence

private theorem isLUB_trunc {X : Type u} (t : Coterm SemiringOp X) :
    IsLUB (Set.range fun d : ℕ ↦ t.trunc d) t := by
  refine ⟨by rintro _ ⟨d, rfl⟩; exact Coterm.trunc_le d t, fun u hu p l hp ↦ ?_⟩
  exact hu ⟨p.length + 1, rfl⟩ p l (by simp [hp])

private theorem isAlgebraicPowerSeries_of_isRegular {X : Type u}
    {t : Coterm SemiringOp X} (ht : t.IsRegular) :
    IsAlgebraicPowerSeries (Coterm.evalHom (Sig := SemiringSig) singletonSeries t) := by
  classical
  let Sfin : Finset (Coterm SemiringOp X) := ht.toFinset
  let e : Fin Sfin.card ≃ ↥Sfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Sfin)).symm
  let node : Fin Sfin.card → Coterm SemiringOp X := fun i ↦ (e i).1
  let child : Fin Sfin.card → ℕ → Fin Sfin.card := fun i m ↦
    e.symm ⟨(node i).subtree [m], by
      obtain ⟨p, hp⟩ := ht.mem_toFinset.mp (e i).2
      exact ht.mem_toFinset.mpr ⟨p ++ [m],
        (Coterm.subtree_append t p [m]).symm.trans (congrArg (·.subtree [m]) hp)⟩⟩
  let sys : AlgPowerSystem X Sfin.card := fun i ↦
    match (node i).label [] with
    | none => .bot
    | some (.var x) => .var (.inl x)
    | some (.op _ f) => .op f (fun m ↦ .var (.inr (child i m.val)))
  have hiter : ∀ (d : ℕ) (i : Fin Sfin.card),
      (AlgPowerSystem.step sys)^[d] ⊥ i =
        Coterm.evalHom (Sig := SemiringSig) singletonSeries ((node i).trunc d) := fun d ↦ by
    induction d with
    | zero =>
      intro i
      rw [Function.iterate_zero_apply, Coterm.trunc_zero,
        (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_bot]
      rfl
    | succ d ih =>
      intro i
      rw [Function.iterate_succ_apply', AlgPowerSystem.step_apply]
      rcases Coterm.eq_bot_or_eq_var_or_eq_op (node i) with hbot | ⟨x, hvar⟩ | ⟨n, f, args, hop⟩
      · simp [sys, hbot,
          (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_bot]
      · simp only [sys, hvar, Coterm.label_var_nil, PartialTerm.eval_var, Sum.elim_inl,
          Coterm.trunc_var_succ]
        exact (Coterm.evalHom_var (Sig := SemiringSig) singletonSeries x).symm
      · have hlab : (node i).label [] = some (.op n f) := by rw [hop]; rfl
        have hsys : sys i = .op f (fun m ↦ .var (.inr (child i m.val))) := by
          dsimp only [sys]; rw [hlab]
        rw [hsys, PartialTerm.eval_op, hop, Coterm.trunc_op_succ]
        change OrderedAlgebra.op f _ =
          Coterm.evalHom (Sig := SemiringSig) singletonSeries
            (OrderedAlgebra.op (Sig := SemiringSig) f (fun m ↦ (args m).trunc d))
        rw [(Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_op]
        congr 1; funext m
        simp only [PartialTerm.eval_var, Sum.elim_inr, ih]
        have hch : node (child i m.val) = args m := by
          change (e (e.symm ⟨(node i).subtree [m.val], _⟩)).1 = args m
          rw [e.apply_symm_apply]
          change (node i).subtree [m.val] = args m
          rw [hop]
          exact Coterm.subtree_op_cons f args m
        rw [hch]
  let i₀ : Fin Sfin.card := e.symm ⟨t, ht.mem_toFinset.mpr ⟨[], Coterm.subtree_nil t⟩⟩
  refine ⟨Sfin.card, sys, i₀, ?_⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range fun d : ℕ ↦ (node i₀).trunc d) := by
    rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
    exact ⟨(node i₀).trunc (max d₁ d₂), ⟨max d₁ d₂, rfl⟩,
      Coterm.trunc_mono _ (le_max_left d₁ d₂), Coterm.trunc_mono _ (le_max_right d₁ d₂)⟩
  have hlub := (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_isLUB
    (D := Set.range fun d : ℕ ↦ (node i₀).trunc d)
    ⟨(node i₀).trunc 0, 0, rfl⟩ (Set.countable_range _) hdir (isLUB_trunc (node i₀))
  have himg :
      ((Coterm.evalHom (Sig := SemiringSig) singletonSeries) ''
        Set.range fun d : ℕ ↦ (node i₀).trunc d) =
        Set.range fun d : ℕ ↦ (AlgPowerSystem.step sys)^[d] ⊥ i₀ := by
    ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hiter]
  rw [himg] at hlub
  have hnode : node i₀ = t := by
    dsimp only [node, i₀]; rw [e.apply_symm_apply]
  rw [hnode] at hlub
  exact hlub.unique (AlgPowerSystem.isLUB_leastFixpoint sys i₀)

private noncomputable def cotermStep {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (v : Fin k → Coterm SemiringOp X) : Fin k → Coterm SemiringOp X :=
  fun i ↦ (sys i).eval (Sum.elim Coterm.var v)

private theorem cotermStep_eq_bind {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (v : Fin k → Coterm SemiringOp X) (i : Fin k) :
    cotermStep sys v i = (PartialTerm.toCoterm (sys i)).bind (Sum.elim Coterm.var v) := by
  rw [cotermStep, ← Coterm.evalHom_toCoterm (Sig := SemiringSig) (Sum.elim Coterm.var v) (sys i),
    Coterm.evalHom_eq_bindHom (Sig := SemiringSig) (Sum.elim Coterm.var v), Coterm.bindHom_apply]

private theorem cotermStep_mono {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Monotone (cotermStep sys) := by
  intro v₁ v₂ hv i
  exact PartialTerm.eval_mono_env
    (fun z ↦ by cases z with | inl _ => exact le_rfl | inr j => exact hv j) (sys i)

private theorem cotermStep_iter_mono {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Monotone (fun d : ℕ ↦ (cotermStep sys)^[d] ⊥) :=
  monotone_nat_of_le_succ fun d ↦ by
    induction d with
    | zero => exact bot_le
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact cotermStep_mono sys ih

private theorem cotermStep_iter_directed {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k)
    (i : Fin k) : DirectedOn (· ≤ ·) (Set.range fun d : ℕ ↦ (cotermStep sys)^[d] ⊥ i) := by
  rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
  exact ⟨(cotermStep sys)^[max d₁ d₂] ⊥ i, ⟨max d₁ d₂, rfl⟩,
    cotermStep_iter_mono sys (le_max_left d₁ d₂) i,
    cotermStep_iter_mono sys (le_max_right d₁ d₂) i⟩

private noncomputable def cotermLfp {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    Fin k → Coterm SemiringOp X :=
  fun i ↦ Coterm.consistentSup (Set.range fun d : ℕ ↦ (cotermStep sys)^[d] ⊥ i)
    (Coterm.isConsistent_of_directedOn (cotermStep_iter_directed sys i))

private theorem isLUB_cotermLfp {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) (i : Fin k) :
    IsLUB (Set.range fun d : ℕ ↦ (cotermStep sys)^[d] ⊥ i) (cotermLfp sys i) :=
  Coterm.isLUB_consistentSup _

private theorem cotermLfp_eq {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) :
    cotermStep sys (cotermLfp sys) = cotermLfp sys := by
  funext i
  have hchain := isLUB_eval_chain (A := Coterm SemiringOp X) Coterm.var
    (cotermStep_iter_mono sys) (isLUB_cotermLfp sys) (sys i)
  have hrange :
      (Set.range fun d : ℕ ↦ (sys i).eval (Sum.elim Coterm.var ((cotermStep sys)^[d] ⊥))) =
        Set.range fun d : ℕ ↦ (cotermStep sys)^[d + 1] ⊥ i := by
    ext t; simp only [Set.mem_range, Function.iterate_succ_apply', cotermStep]
  rw [hrange] at hchain
  exact hchain.unique (isLUB_range_succ_of_bot rfl (isLUB_cotermLfp sys i))

private theorem evalHom_cotermLfp {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) (i : Fin k) :
    Coterm.evalHom (Sig := SemiringSig) singletonSeries (cotermLfp sys i) =
      AlgPowerSystem.leastFixpoint sys i := by
  have hiter : ∀ (d : ℕ) (j : Fin k),
      Coterm.evalHom (Sig := SemiringSig) singletonSeries ((cotermStep sys)^[d] ⊥ j) =
        (AlgPowerSystem.step sys)^[d] ⊥ j := fun d ↦ by
    induction d with
    | zero =>
      intro j
      exact (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_bot
    | succ d ih =>
      intro j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        cotermStep, AlgPowerSystem.step_apply]
      have hmap := PartialTerm.map_eval
        (Coterm.evalHom (Sig := SemiringSig) singletonSeries).toOrderedAlgebraHom
        (Sum.elim Coterm.var ((cotermStep sys)^[d] ⊥)) (sys j)
      refine hmap.trans ?_
      congr 1; funext z
      cases z with
      | inl x => exact Coterm.evalHom_var (Sig := SemiringSig) singletonSeries x
      | inr m => exact ih m
  have hlub := (Coterm.evalHom (Sig := SemiringSig) singletonSeries).map_isLUB
    (D := Set.range fun d : ℕ ↦ (cotermStep sys)^[d] ⊥ i)
    ⟨(cotermStep sys)^[0] ⊥ i, 0, rfl⟩ (Set.countable_range _)
    (cotermStep_iter_directed sys i) (isLUB_cotermLfp sys i)
  have himg :
      ((Coterm.evalHom (Sig := SemiringSig) singletonSeries) ''
        Set.range fun d : ℕ ↦ (cotermStep sys)^[d] ⊥ i) =
        Set.range fun d : ℕ ↦ (AlgPowerSystem.step sys)^[d] ⊥ i := by
    ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hiter]
  rw [himg] at hlub
  exact hlub.unique (AlgPowerSystem.isLUB_leastFixpoint sys i)

private theorem isRegular_cotermLfp {X : Type u} {k : ℕ} (sys : AlgPowerSystem X k) (i : Fin k) :
    (cotermLfp sys i).IsRegular := by
  let σ : X ⊕ Fin k → Coterm SemiringOp X := Sum.elim Coterm.var (cotermLfp sys)
  let S : Set (Coterm SemiringOp X) :=
    insert ⊥ (⋃ j : Fin k, (fun s ↦ s.bind σ) '' Set.range (PartialTerm.toCoterm (sys j)).subtree)
  have hSfin : S.Finite :=
    Set.Finite.insert ⊥ (Set.finite_iUnion fun j ↦
      (Coterm.isRegular_of_isFinite (PartialTerm.isFinite_toCoterm (sys j))).image _)
  have hfix : ∀ j : Fin k, cotermLfp sys j = (PartialTerm.toCoterm (sys j)).bind σ := fun j ↦
    (congrFun (cotermLfp_eq sys) j).symm.trans (cotermStep_eq_bind sys (cotermLfp sys) j)
  have hsub_of_iter : ∀ (d : ℕ) (j : Fin k) (p : List ℕ) (l : CotermLabel SemiringOp X),
      ((cotermStep sys)^[d] ⊥ j).label p = some l → (cotermLfp sys j).subtree p ∈ S := fun d ↦ by
    induction d with
    | zero => intro _ _ _ h; cases h
    | succ d ih =>
      intro j p l h
      rw [Function.iterate_succ_apply', cotermStep_eq_bind] at h
      let t : Coterm SemiringOp (X ⊕ Fin k) := PartialTerm.toCoterm (sys j)
      rcases Coterm.label_bind_eq_some_iff.mp h with
        ⟨n, f, rfl, ht⟩ | ⟨p₁, p₂, z, rfl, hp₁, hz⟩
      · have hno : ∀ q₁ q₂ z, p = q₁ ++ q₂ → t.label q₁ ≠ some (.var z) := by
          intro q₁ q₂ z hp hvar
          cases q₂ with
          | nil =>
            rw [List.append_nil] at hp; rw [hp, hvar] at ht; cases ht
          | cons m r =>
            rw [hp, Coterm.label_append_of_var hvar (List.cons_ne_nil m r)] at ht; cases ht
        rw [hfix j, Coterm.subtree_bind_of_no_var_prefix hno]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, t.subtree p, ⟨p, rfl⟩, rfl⟩)
      · cases z with
        | inl x =>
          obtain ⟨rfl, _⟩ := Coterm.label_var_eq_some_iff.mp hz
          rw [hfix j, Coterm.subtree_bind_of_var_prefix hp₁, Coterm.subtree_nil]
          have hst : (t.subtree p₁).bind σ = σ (.inl x) := by
            rw [Coterm.subtree_eq_var_of_label_var hp₁, Coterm.bind_var]
          rw [← hst]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, t.subtree p₁, ⟨p₁, rfl⟩, rfl⟩)
        | inr m =>
          rw [hfix j, Coterm.subtree_bind_of_var_prefix hp₁]
          exact ih m p₂ l hz
  refine hSfin.subset ?_
  rintro _ ⟨p, rfl⟩
  cases h : (cotermLfp sys i).label p with
  | none =>
    have hbot : (cotermLfp sys i).subtree p = ⊥ :=
      Coterm.label_nil_eq_none_iff.mp (by simpa [Coterm.label_subtree] using h)
    rw [hbot]; exact Set.mem_insert _ _
  | some l =>
    obtain ⟨_, ⟨d, rfl⟩, hd⟩ :=
      (Coterm.label_consistentSup_eq_some_iff
        (Coterm.isConsistent_of_directedOn (cotermStep_iter_directed sys i))).mp h
    exact hsub_of_iter d i p l hd

/-- **Example 6.1 characterization (`Regalg.tex`, lines 583–595)**: a countable-support power
series belongs to `algSystemPowerSeriesSubalgebra X` (i.e. is a component of the least fixpoint
of a finite algebraic equation system) if and only if it belongs to the regular coterm image
subalgebra `deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig) singletonSeries`. -/
theorem mem_algSystemPowerSeriesSubalgebra_iff_mem_deltaImage {X : Type}
    {f : CountablePowerSeries X} :
    f ∈ algSystemPowerSeriesSubalgebra X ↔
      f ∈ deltaImageSubalgebra (QuasiRegularFamily.regular SemiringSig)
        (singletonSeries (X := X)) := by
  constructor
  · rintro ⟨k, sys, i, rfl⟩
    exact ⟨⟨cotermLfp sys i, isRegular_cotermLfp sys i⟩, evalHom_cotermLfp sys i⟩
  · rintro ⟨t, rfl⟩
    exact isAlgebraicPowerSeries_of_isRegular t.2

/-- The finite-system algebraic power series subalgebra coincides identically with
`algebraicPowerSeriesSubalgebra X`. -/
theorem algSystemPowerSeriesSubalgebra_eq_algebraicPowerSeriesSubalgebra (X : Type) :
    algSystemPowerSeriesSubalgebra X = algebraicPowerSeriesSubalgebra X :=
  OrderedSubalgebra.ext fun _ ↦ mem_algSystemPowerSeriesSubalgebra_iff_mem_deltaImage

/-- A countable-support formal power series belongs to `algebraicPowerSeriesSubalgebra X`
if and only if it satisfies `IsAlgebraicPowerSeries` (is a component of the least fixpoint of
a finite polynomial equation system over $X$). -/
theorem mem_algebraicPowerSeriesSubalgebra_iff_isAlgebraicPowerSeries {X : Type}
    {f : CountablePowerSeries X} :
    f ∈ algebraicPowerSeriesSubalgebra X ↔ IsAlgebraicPowerSeries f := by
  rw [← algSystemPowerSeriesSubalgebra_eq_algebraicPowerSeriesSubalgebra X]
  rfl

end RegularEquivalence

end Papers.arxiv_1612_02106
