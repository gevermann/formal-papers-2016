module

public import Mathlib.Data.Finsupp.Defs
public import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Definitions for Parity and Color Symmetry of Reduced-Expression Graphs

This module provides the foundational definitions and basic API for Sections 2, 3, 4, 5, and 6 of
Alexander Postnikov and Darij Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé*
(`arXiv:1603.03138v6`, `bcl.tex`, dated October 25, 2017 with corrections June 13, 2026; published
in *New York Journal of Mathematics*, Vol. 23 (2017), pp. 1581–1610), for an arbitrary Coxeter
system `cs : CoxeterSystem M W` without finiteness assumptions on `B` or `W`.

## Main definitions

* `Papers.arxiv_1603_03138.leftAlternatingWord`, `Papers.arxiv_1603_03138.leftBraidWord`,
  `Papers.arxiv_1603_03138.ReducedWord`, `Papers.arxiv_1603_03138.IsBraidMoveAt`:
  left-starting alternating braid words, reduced expressions for `w : W`, and elementary
  index-pair braid moves bridged to `TauCeti.GroupTheory.Coxeter.Matsumoto`.
* `Papers.arxiv_1603_03138.braidPairs`, `Papers.arxiv_1603_03138.braidPairSetoid`,
  `Papers.arxiv_1603_03138.BraidColor`, `Papers.arxiv_1603_03138.braidColorMk`,
  `Papers.arxiv_1603_03138.braidColorOp`:
  finite-order pairs of distinct simple reflections $\mathfrak{M}$, simultaneous conjugacy
  $\sim$, quotient colors $\mathfrak{M}/\sim$, and color opposite $c^{\mathrm{op}}$.
* `Papers.arxiv_1603_03138.conjBraidPairs`, `Papers.arxiv_1603_03138.conjBraidPairSetoid`,
  `Papers.arxiv_1603_03138.ConjBraidColor`, `Papers.arxiv_1603_03138.conjBraidColorMk`,
  `Papers.arxiv_1603_03138.conjBraidColorOp`, `Papers.arxiv_1603_03138.colorToConjClass`:
  conjugate braid pairs $\mathfrak{N} = \bigcup_{x \in W} x \mathfrak{M} x^{-1}$, equivalence
  $\approx$, and the lifted subset $c_{\mathfrak{N}} = [[P]] \subseteq \mathfrak{N}$.
* `Papers.arxiv_1603_03138.IsSimpleBraidMove`, `Papers.arxiv_1603_03138.Expression`,
  `Papers.arxiv_1603_03138.ReducedWordArc`, `Papers.arxiv_1603_03138.ExpressionArc`,
  `Papers.arxiv_1603_03138.ReducedWordCycle`, `Papers.arxiv_1603_03138.ExpressionCycle`:
  elementary $(s, t)$-braid moves (Definition 2.1), uniqueness of move pairs, arcs and directed
  cycles in $\mathcal{R}(w)$ (Definition 2.2) and $\mathcal{E}(w)$ (Section 6), and arc-color
  counting functions.
* `Papers.arxiv_1603_03138.leftMulWord`, `Papers.arxiv_1603_03138.rightMulWord`,
  `Papers.arxiv_1603_03138.conjWord`, `Papers.arxiv_1603_03138.dihedralSubgroup`,
  `Papers.arxiv_1603_03138.rhoWord`:
  $W$-biset word actions (Definition 3.1), dihedral subgroups $D_{s,t}$, and reflection words
  $\rho_{s,t}$ (Definition 3.2).
* `Papers.arxiv_1603_03138.hasSubword`, `Papers.arxiv_1603_03138.hasVec`,
  `Papers.arxiv_1603_03138.coordSum`:
  the subword indicator $\mathrm{has}_{s,t}$ and free $\mathbb{Z}$-module element
  $\mathrm{Has}\,\overrightarrow{a} \in \mathbb{Z}[\mathfrak{N}]$ (Definition 4.1), and subset
  coordinate sums $\mathrm{coord}_N\,z$ (Section 5).
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem
open scoped List

section BraidWords

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Left-alternating braid words, reduced words, and elementary index-pair braid moves -/

/-- The alternating word of length `k` starting with `i` and alternating `i, j, i, j, …`. -/
@[expose] def leftAlternatingWord (i j : B) : ℕ → List B
  | 0 => []
  | k + 1 => i :: leftAlternatingWord j i k

@[simp]
theorem leftAlternatingWord_zero (i j : B) : leftAlternatingWord i j 0 = [] :=
  rfl

@[simp]
theorem leftAlternatingWord_succ (i j : B) (k : ℕ) :
    leftAlternatingWord i j (k + 1) = i :: leftAlternatingWord j i k :=
  rfl

@[simp]
theorem length_leftAlternatingWord (i j : B) (k : ℕ) :
    (leftAlternatingWord i j k).length = k := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Bridge between `leftAlternatingWord` (starting with `i`) and Mathlib's `alternatingWord`
(ending with `j`). -/
theorem leftAlternatingWord_eq_alternatingWord (i j : B) (k : ℕ) :
    leftAlternatingWord i j k =
      if Even k then alternatingWord i j k else alternatingWord j i k := by
  induction k generalizing i j with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [leftAlternatingWord_succ, ih j i]
    by_cases hk : Even k
    · simp [hk, show ¬ Even (k + 1) by simpa [Nat.even_add_one] using hk, alternatingWord_succ']
    · simp [hk, show Even (k + 1) by simpa [Nat.even_add_one] using hk, alternatingWord_succ']

/-- The left-starting braid word for `(i, j)` in `M`: the alternating word `i, j, i, …` of length
`M i j`. -/
@[expose] def leftBraidWord (M : CoxeterMatrix B) (i j : B) : List B :=
  leftAlternatingWord i j (M i j)

theorem leftBraidWord_def (M : CoxeterMatrix B) (i j : B) :
    leftBraidWord M i j = leftAlternatingWord i j (M i j) :=
  rfl

@[simp]
theorem length_leftBraidWord (M : CoxeterMatrix B) (i j : B) :
    (leftBraidWord M i j).length = M i j :=
  length_leftAlternatingWord i j (M i j)

/-- Bridge between `leftBraidWord` and Mathlib's `braidWord`. -/
theorem leftBraidWord_eq_braidWord (M : CoxeterMatrix B) (i j : B) :
    leftBraidWord M i j =
      if Even (M i j) then braidWord M i j else braidWord M j i := by
  rw [leftBraidWord, leftAlternatingWord_eq_alternatingWord]
  split_ifs <;> simp [braidWord, M.symmetric j i]

/-- The two left-starting braid words for `(i, j)` spell the same group element. -/
theorem wordProd_leftBraidWord_eq (cs : CoxeterSystem M W) (i j : B) :
    cs.wordProd (leftBraidWord M i j) = cs.wordProd (leftBraidWord M j i) := by
  rw [leftBraidWord_eq_braidWord, leftBraidWord_eq_braidWord, M.symmetric j i]
  split_ifs
  · exact cs.wordProd_braidWord_eq i j
  · exact cs.wordProd_braidWord_eq j i

/-- Every left-starting braid word is reduced. -/
theorem isReduced_leftBraidWord (cs : CoxeterSystem M W) (i j : B) :
    cs.IsReduced (leftBraidWord M i j) := by
  rw [leftBraidWord_eq_braidWord]
  split_ifs
  · exact cs.isReduced_braidWord i j
  · exact cs.isReduced_braidWord j i

/-- The subtype of reduced words spelling a group element `w : W`. -/
abbrev ReducedWord (cs : CoxeterSystem M W) (w : W) : Type _ :=
  {u : List B // cs.IsReduced u ∧ cs.wordProd u = w}

/-- Two words `u, v : List B` differ by a single genuine braid move on the generator pair `(i, j)`
(`i ≠ j`, `M i j ≠ 0`) when `u = pre ++ leftBraidWord M i j ++ suf` and
`v = pre ++ leftBraidWord M j i ++ suf`. -/
def IsBraidMoveAt (M : CoxeterMatrix B) (i j : B) (u v : List B) : Prop :=
  ∃ pre suf : List B, i ≠ j ∧ M i j ≠ 0 ∧
    u = pre ++ leftBraidWord M i j ++ suf ∧ v = pre ++ leftBraidWord M j i ++ suf

theorem isBraidMoveAt_iff (M : CoxeterMatrix B) (i j : B) (u v : List B) :
    IsBraidMoveAt M i j u v ↔
      ∃ pre suf : List B, i ≠ j ∧ M i j ≠ 0 ∧
        u = pre ++ leftBraidWord M i j ++ suf ∧ v = pre ++ leftBraidWord M j i ++ suf :=
  Iff.rfl

namespace IsBraidMoveAt

theorem symm {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) :
    IsBraidMoveAt M j i v u := by
  obtain ⟨pre, suf, hij, h0, rfl, rfl⟩ := h
  exact ⟨pre, suf, hij.symm, by rwa [M.symmetric], rfl, rfl⟩

theorem ne {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) : u ≠ v := by
  obtain ⟨pre, suf, hij, hM, rfl, rfl⟩ := h
  intro heq
  have hmid := List.append_cancel_left (List.append_cancel_right heq)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hM
  have hM' : M j i = k + 1 := (M.symmetric j i).trans hk
  rw [leftBraidWord, leftBraidWord, hk, hM', leftAlternatingWord_succ,
    leftAlternatingWord_succ] at hmid
  exact hij (List.cons.inj hmid).1

theorem isBraidMove {i j : B} {u v : List B} (h : IsBraidMoveAt M i j u v) :
    IsBraidMove M u v := by
  obtain ⟨pre, suf, _, _, rfl, rfl⟩ := h
  by_cases hpar : Even (M i j)
  · simpa [leftBraidWord_eq_braidWord, hpar, M.symmetric j i] using
      IsBraidMove.mk (M := M) pre suf i j
  · simpa [leftBraidWord_eq_braidWord, hpar, M.symmetric j i] using
      IsBraidMove.mk (M := M) pre suf j i

end IsBraidMoveAt

end BraidWords

section BraidPairs

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Finite-order distinct simple-reflection pairs and colors -/

/-- The set $\mathfrak{M}$ of pairs `(s, t)` of distinct simple reflections of `cs` whose product
`s * t` has finite order. -/
def braidPairs : Set (W × W) :=
  {p | ∃ i j : B, i ≠ j ∧ M i j ≠ 0 ∧ p = (cs.simple i, cs.simple j)}

theorem braidPairs_def :
    braidPairs cs = {p | ∃ i j : B, i ≠ j ∧ M i j ≠ 0 ∧ p = (cs.simple i, cs.simple j)} := by
  rfl

theorem mem_braidPairs_iff {p : W × W} :
    p ∈ braidPairs cs ↔ ∃ i j : B, i ≠ j ∧ M i j ≠ 0 ∧ p = (cs.simple i, cs.simple j) :=
  Iff.rfl

theorem simple_mem_braidPairs_iff {i j : B} :
    (cs.simple i, cs.simple j) ∈ braidPairs cs ↔ i ≠ j ∧ M i j ≠ 0 := by
  constructor
  · rintro ⟨i', j', hij, hM, h⟩
    obtain ⟨hi, hj⟩ := Prod.mk.inj h
    have hi' : i = i' := cs.simple_injective hi
    have hj' : j = j' := cs.simple_injective hj
    subst hi'; subst hj'
    exact ⟨hij, hM⟩
  · rintro ⟨hij, hM⟩
    exact ⟨i, j, hij, hM, rfl⟩

/-- Characterization of `braidPairs cs` directly in terms of simple reflections, distinctness,
and finite order of the product. -/
theorem mem_braidPairs_iff_orderOf {p : W × W} :
    p ∈ braidPairs cs ↔
      p.1 ∈ Set.range cs.simple ∧ p.2 ∈ Set.range cs.simple ∧
        p.1 ≠ p.2 ∧ orderOf (p.1 * p.2) ≠ 0 := by
  constructor
  · rintro ⟨i, j, hij, hM, rfl⟩
    refine ⟨⟨i, rfl⟩, ⟨j, rfl⟩, cs.simple_injective.ne hij, ?_⟩
    rwa [cs.orderOf_simple_mul_simple]
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hne, hord⟩
    have hij : i ≠ j := by
      rintro rfl
      exact hne (hi.symm.trans hj)
    have hM : M i j ≠ 0 := by
      rw [← cs.orderOf_simple_mul_simple, hi, hj]
      exact hord
    exact ⟨i, j, hij, hM, Prod.ext hi.symm hj.symm⟩

theorem braidPairs_swap_iff {p : W × W} : p.swap ∈ braidPairs cs ↔ p ∈ braidPairs cs := by
  have aux : ∀ q : W × W, q ∈ braidPairs cs → q.swap ∈ braidPairs cs := by
    rintro q ⟨i, j, hij, hM, hq⟩
    refine ⟨j, i, hij.symm, ?_, ?_⟩
    · rwa [M.symmetric]
    · rw [hq, Prod.swap_prod_mk]
  exact ⟨fun h ↦ by simpa using aux p.swap h, aux p⟩

/-- Entries of a pair in `braidPairs cs` are distinct. -/
theorem braidPairs_ne {p : W × W} (hp : p ∈ braidPairs cs) : p.1 ≠ p.2 :=
  ((mem_braidPairs_iff_orderOf cs).mp hp).2.2.1

/-- The product of the two entries of a pair in `braidPairs cs` has finite (nonzero) order. -/
theorem braidPairs_orderOf_ne_zero {p : W × W} (hp : p ∈ braidPairs cs) :
    orderOf (p.1 * p.2) ≠ 0 :=
  ((mem_braidPairs_iff_orderOf cs).mp hp).2.2.2

/-- The product of the two entries of a pair in `braidPairs cs` has order at least `2`. -/
theorem two_le_orderOf_of_mem_braidPairs {p : W × W} (hp : p ∈ braidPairs cs) :
    2 ≤ orderOf (p.1 * p.2) := by
  obtain ⟨i, j, hij, hM, rfl⟩ := hp
  have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
  rw [cs.orderOf_simple_mul_simple]
  omega

/-- The first coordinate of a pair in `braidPairs cs` is a reflection. -/
theorem braidPairs_isReflection_left {p : W × W} (hp : p ∈ braidPairs cs) :
    cs.IsReflection p.1 := by
  obtain ⟨i, _, _, _, rfl⟩ := hp
  exact cs.isReflection_simple i

/-- The second coordinate of a pair in `braidPairs cs` is a reflection. -/
theorem braidPairs_isReflection_right {p : W × W} (hp : p ∈ braidPairs cs) :
    cs.IsReflection p.2 := by
  obtain ⟨_, j, _, _, rfl⟩ := hp
  exact cs.isReflection_simple j

/-- Simultaneous conjugation equivalence relation $\sim$ on `braidPairs cs`. -/
def braidPairSetoid : Setoid (braidPairs cs) where
  r p p' := ∃ q : W, q * p.1.1 * q⁻¹ = p'.1.1 ∧ q * p.1.2 * q⁻¹ = p'.1.2
  iseqv :=
    ⟨fun _ ↦ ⟨1, by simp⟩,
     fun ⟨q, h1, h2⟩ ↦ ⟨q⁻¹, by simp [← h1, mul_assoc], by simp [← h2, mul_assoc]⟩,
     fun ⟨q₁, h1, h2⟩ ⟨q₂, h3, h4⟩ ↦
       ⟨q₂ * q₁,
        by rw [← h3, ← h1, mul_inv_rev]; simp [mul_assoc],
        by rw [← h4, ← h2, mul_inv_rev]; simp [mul_assoc]⟩⟩

theorem braidPairSetoid_r_iff (p p' : braidPairs cs) :
    (braidPairSetoid cs).r p p' ↔
      ∃ q : W, q * p.1.1 * q⁻¹ = p'.1.1 ∧ q * p.1.2 * q⁻¹ = p'.1.2 :=
  Iff.rfl

/-- The set of arc colors $\mathfrak{M}/\sim$ of the reduced-expression graph. -/
def BraidColor : Type _ := Quotient (braidPairSetoid cs)

/-- The arc color `[(s, t)]` represented by a pair `p : braidPairs cs`. -/
def braidColorMk (p : braidPairs cs) : BraidColor cs :=
  Quotient.mk (braidPairSetoid cs) p

@[elab_as_elim]
theorem braidColor_ind {motive : BraidColor cs → Prop}
    (mk : ∀ p : braidPairs cs, motive (braidColorMk cs p)) (c : BraidColor cs) : motive c :=
  Quotient.ind mk c

theorem braidColor_surjective : Function.Surjective (braidColorMk cs) :=
  Quotient.mk_surjective

theorem braidColorMk_eq_iff (p p' : braidPairs cs) :
    braidColorMk cs p = braidColorMk cs p' ↔
      ∃ q : W, q * p.1.1 * q⁻¹ = p'.1.1 ∧ q * p.1.2 * q⁻¹ = p'.1.2 :=
  Quotient.eq

/-- The opposite color $c^{\mathrm{op}}$ obtained by swapping the two elements of a pair. -/
def braidColorOp : BraidColor cs → BraidColor cs :=
  Quotient.map
    (fun p : braidPairs cs ↦ ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩)
    (fun _ _ ⟨q, h1, h2⟩ ↦ ⟨q, h2, h1⟩)

@[simp]
theorem braidColorOp_mk (p : braidPairs cs) :
    braidColorOp cs (braidColorMk cs p) =
      braidColorMk cs ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩ := by
  rfl

@[simp]
theorem braidColorOp_op (c : BraidColor cs) :
    braidColorOp cs (braidColorOp cs c) = c := by
  induction c using braidColor_ind cs with
  | mk p =>
    rw [braidColorOp_mk, braidColorOp_mk]
    congr 1

theorem braidColorOp_involutive : Function.Involutive (braidColorOp cs) :=
  braidColorOp_op cs

theorem braidColorOp_injective : Function.Injective (braidColorOp cs) :=
  (braidColorOp_involutive cs).injective

theorem braidColorOp_eq_iff (c₁ c₂ : BraidColor cs) :
    braidColorOp cs c₁ = c₂ ↔ c₁ = braidColorOp cs c₂ :=
  (braidColorOp_involutive cs).eq_iff

/-! ### Conjugate braid pairs and equivalence classes -/

/-- The set $\mathfrak{N} = \bigcup_{x \in W} x \mathfrak{M} x^{-1}$ of conjugates of pairs in
`braidPairs cs`. -/
def conjBraidPairs : Set (W × W) :=
  {p | ∃ q : W, ∃ m ∈ braidPairs cs, p = (q * m.1 * q⁻¹, q * m.2 * q⁻¹)}

theorem conjBraidPairs_def :
    conjBraidPairs cs =
      {p | ∃ q : W, ∃ m ∈ braidPairs cs, p = (q * m.1 * q⁻¹, q * m.2 * q⁻¹)} := by
  rfl

theorem mem_conjBraidPairs_iff {p : W × W} :
    p ∈ conjBraidPairs cs ↔
      ∃ q : W, ∃ m ∈ braidPairs cs, p = (q * m.1 * q⁻¹, q * m.2 * q⁻¹) :=
  Iff.rfl

/-- Every pair in `braidPairs cs` belongs to `conjBraidPairs cs`. -/
theorem braidPairs_subset_conjBraidPairs : braidPairs cs ⊆ conjBraidPairs cs :=
  fun p hp ↦ ⟨1, p, hp, by simp⟩

theorem conjBraidPairs_swap_iff {p : W × W} :
    p.swap ∈ conjBraidPairs cs ↔ p ∈ conjBraidPairs cs := by
  have aux : ∀ r : W × W, r ∈ conjBraidPairs cs → r.swap ∈ conjBraidPairs cs := by
    rintro r ⟨q, m, hm, hr⟩
    refine ⟨q, m.swap, (braidPairs_swap_iff cs).mpr hm, ?_⟩
    rw [hr, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h ↦ by simpa using aux p.swap h, aux p⟩

/-- `conjBraidPairs cs` is closed under simultaneous conjugation by any `q : W`. -/
theorem conjBraidPairs_conj_mem {p : W × W} (q : W) (hp : p ∈ conjBraidPairs cs) :
    (q * p.1 * q⁻¹, q * p.2 * q⁻¹) ∈ conjBraidPairs cs := by
  obtain ⟨x, m, hm, rfl⟩ := hp
  refine ⟨q * x, m, hm, ?_⟩
  simp only [mul_inv_rev, mul_assoc]

theorem conjBraidPairs_conj_iff {p : W × W} (q : W) :
    (q * p.1 * q⁻¹, q * p.2 * q⁻¹) ∈ conjBraidPairs cs ↔ p ∈ conjBraidPairs cs := by
  refine ⟨fun h ↦ ?_, conjBraidPairs_conj_mem cs q⟩
  have h' := conjBraidPairs_conj_mem cs q⁻¹ h
  simpa [mul_assoc] using h'

/-- The first coordinate of a pair in `conjBraidPairs cs` is a reflection. -/
theorem conjBraidPairs_isReflection_left {p : W × W} (hp : p ∈ conjBraidPairs cs) :
    cs.IsReflection p.1 := by
  obtain ⟨q, m, hm, rfl⟩ := hp
  exact (cs.isReflection_conj_iff q m.1).mpr (braidPairs_isReflection_left cs hm)

/-- The second coordinate of a pair in `conjBraidPairs cs` is a reflection. -/
theorem conjBraidPairs_isReflection_right {p : W × W} (hp : p ∈ conjBraidPairs cs) :
    cs.IsReflection p.2 := by
  obtain ⟨q, m, hm, rfl⟩ := hp
  exact (cs.isReflection_conj_iff q m.2).mpr (braidPairs_isReflection_right cs hm)

/-- Entries of a pair in `conjBraidPairs cs` are distinct. -/
theorem conjBraidPairs_ne {p : W × W} (hp : p ∈ conjBraidPairs cs) : p.1 ≠ p.2 := by
  obtain ⟨q, m, hm, rfl⟩ := hp
  intro h
  exact braidPairs_ne cs hm (mul_left_cancel (mul_right_cancel h))

/-- The product of the two entries of a pair in `conjBraidPairs cs` has finite order. -/
theorem conjBraidPairs_orderOf_ne_zero {p : W × W} (hp : p ∈ conjBraidPairs cs) :
    orderOf (p.1 * p.2) ≠ 0 := by
  obtain ⟨q, m, hm, rfl⟩ := hp
  have hconj : (q * m.1 * q⁻¹) * (q * m.2 * q⁻¹) = MulAut.conj q (m.1 * m.2) := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hconj, MulEquiv.orderOf_eq]
  exact braidPairs_orderOf_ne_zero cs hm

/-- The product of the two entries of a pair in `conjBraidPairs cs` has order at least `2`. -/
theorem two_le_orderOf_of_mem_conjBraidPairs {p : W × W} (hp : p ∈ conjBraidPairs cs) :
    2 ≤ orderOf (p.1 * p.2) := by
  obtain ⟨q, m, hm, rfl⟩ := hp
  have hconj : (q * m.1 * q⁻¹) * (q * m.2 * q⁻¹) = MulAut.conj q (m.1 * m.2) := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hconj, MulEquiv.orderOf_eq]
  exact two_le_orderOf_of_mem_braidPairs cs hm

/-- Simultaneous conjugation equivalence relation $\approx$ on `conjBraidPairs cs`. -/
def conjBraidPairSetoid : Setoid (conjBraidPairs cs) where
  r r r' := ∃ q : W, q * r.1.1 * q⁻¹ = r'.1.1 ∧ q * r.1.2 * q⁻¹ = r'.1.2
  iseqv :=
    ⟨fun _ ↦ ⟨1, by simp⟩,
     fun ⟨q, h1, h2⟩ ↦ ⟨q⁻¹, by simp [← h1, mul_assoc], by simp [← h2, mul_assoc]⟩,
     fun ⟨q₁, h1, h2⟩ ⟨q₂, h3, h4⟩ ↦
       ⟨q₂ * q₁,
        by rw [← h3, ← h1, mul_inv_rev]; simp [mul_assoc],
        by rw [← h4, ← h2, mul_inv_rev]; simp [mul_assoc]⟩⟩

theorem conjBraidPairSetoid_r_iff (r r' : conjBraidPairs cs) :
    (conjBraidPairSetoid cs).r r r' ↔
      ∃ q : W, q * r.1.1 * q⁻¹ = r'.1.1 ∧ q * r.1.2 * q⁻¹ = r'.1.2 :=
  Iff.rfl

/-- Quotient of `conjBraidPairs cs` by simultaneous conjugation $\approx$. -/
def ConjBraidColor : Type _ := Quotient (conjBraidPairSetoid cs)

/-- The equivalence class `[[r]]` of `r : conjBraidPairs cs` in `ConjBraidColor cs`. -/
def conjBraidColorMk (r : conjBraidPairs cs) : ConjBraidColor cs :=
  Quotient.mk (conjBraidPairSetoid cs) r

@[elab_as_elim]
theorem conjBraidColor_ind {motive : ConjBraidColor cs → Prop}
    (mk : ∀ r : conjBraidPairs cs, motive (conjBraidColorMk cs r))
    (c : ConjBraidColor cs) : motive c :=
  Quotient.ind mk c

theorem conjBraidColor_surjective : Function.Surjective (conjBraidColorMk cs) :=
  Quotient.mk_surjective

theorem conjBraidColorMk_eq_iff (r r' : conjBraidPairs cs) :
    conjBraidColorMk cs r = conjBraidColorMk cs r' ↔
      ∃ q : W, q * r.1.1 * q⁻¹ = r'.1.1 ∧ q * r.1.2 * q⁻¹ = r'.1.2 :=
  Quotient.eq

/-- Swapping the two entries of a pair on `ConjBraidColor cs`. -/
def conjBraidColorOp : ConjBraidColor cs → ConjBraidColor cs :=
  Quotient.map
    (fun r : conjBraidPairs cs ↦ ⟨r.1.swap, (conjBraidPairs_swap_iff cs).mpr r.2⟩)
    (fun _ _ ⟨q, h1, h2⟩ ↦ ⟨q, h2, h1⟩)

@[simp]
theorem conjBraidColorOp_mk (r : conjBraidPairs cs) :
    conjBraidColorOp cs (conjBraidColorMk cs r) =
      conjBraidColorMk cs ⟨r.1.swap, (conjBraidPairs_swap_iff cs).mpr r.2⟩ := by
  rfl

@[simp]
theorem conjBraidColorOp_op (c : ConjBraidColor cs) :
    conjBraidColorOp cs (conjBraidColorOp cs c) = c := by
  induction c using conjBraidColor_ind cs with
  | mk r =>
    rw [conjBraidColorOp_mk, conjBraidColorOp_mk]
    congr 1

theorem conjBraidColorOp_involutive : Function.Involutive (conjBraidColorOp cs) :=
  conjBraidColorOp_op cs

theorem conjBraidColorOp_injective : Function.Injective (conjBraidColorOp cs) :=
  (conjBraidColorOp_involutive cs).injective

/-- The equivalence class $c_{\mathfrak{N}} = [[P]] \subseteq \mathfrak{N}$ associated to an
arc color $c = [P] \in \mathfrak{M}/\sim$. -/
def colorToConjClass : BraidColor cs → Set (conjBraidPairs cs) :=
  Quotient.lift
    (fun p : braidPairs cs ↦
      {r : conjBraidPairs cs | ∃ q : W, q * p.1.1 * q⁻¹ = r.1.1 ∧ q * p.1.2 * q⁻¹ = r.1.2})
    (by
      rintro p₁ p₂ ⟨q₀, h01, h02⟩
      ext r
      constructor
      · rintro ⟨q, h1, h2⟩
        refine ⟨q * q₀⁻¹, ?_, ?_⟩
        · rw [← h01, ← h1]; simp [mul_assoc]
        · rw [← h02, ← h2]; simp [mul_assoc]
      · rintro ⟨q, h1, h2⟩
        refine ⟨q * q₀, ?_, ?_⟩
        · rw [← h1, ← h01, mul_inv_rev]; simp [mul_assoc]
        · rw [← h2, ← h02, mul_inv_rev]; simp [mul_assoc])

theorem mem_colorToConjClass_mk_iff (p : braidPairs cs) (r : conjBraidPairs cs) :
    r ∈ colorToConjClass cs (braidColorMk cs p) ↔
      ∃ q : W, q * p.1.1 * q⁻¹ = r.1.1 ∧ q * p.1.2 * q⁻¹ = r.1.2 :=
  Iff.rfl

theorem mem_colorToConjClass_swap_iff (c : BraidColor cs) (r : conjBraidPairs cs) :
    (⟨r.1.swap, (conjBraidPairs_swap_iff cs).mpr r.2⟩ : conjBraidPairs cs) ∈
        colorToConjClass cs c ↔
      r ∈ colorToConjClass cs (braidColorOp cs c) := by
  induction c using braidColor_ind cs with
  | mk p =>
    simp only [braidColorOp_mk, mem_colorToConjClass_mk_iff, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun ⟨q, h1, h2⟩ ↦ ⟨q, h2, h1⟩, fun ⟨q, h1, h2⟩ ↦ ⟨q, h2, h1⟩⟩

theorem mem_colorToConjClass_iff_eq_braidColorMk (p : braidPairs cs) (q : W)
    (c : BraidColor cs) :
    (⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
        conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩ :
        conjBraidPairs cs) ∈ colorToConjClass cs c ↔
      braidColorMk cs p = c := by
  induction c using braidColor_ind cs with
  | mk p' =>
    rw [mem_colorToConjClass_mk_iff, braidColorMk_eq_iff]
    constructor
    · rintro ⟨q', h1, h2⟩
      refine ⟨q'⁻¹ * q, ?_, ?_⟩
      · calc
          q'⁻¹ * q * p.1.1 * (q'⁻¹ * q)⁻¹
            = q'⁻¹ * (q * p.1.1 * q⁻¹) * q' := by simp [mul_inv_rev, mul_assoc]
          _ = q'⁻¹ * (q' * p'.1.1 * q'⁻¹) * q' := by rw [h1]
          _ = p'.1.1 := by simp [mul_assoc]
      · calc
          q'⁻¹ * q * p.1.2 * (q'⁻¹ * q)⁻¹
            = q'⁻¹ * (q * p.1.2 * q⁻¹) * q' := by simp [mul_inv_rev, mul_assoc]
          _ = q'⁻¹ * (q' * p'.1.2 * q'⁻¹) * q' := by rw [h2]
          _ = p'.1.2 := by simp [mul_assoc]
    · rintro ⟨q'', h1, h2⟩
      refine ⟨q * q''⁻¹, ?_, ?_⟩
      · calc
          q * q''⁻¹ * p'.1.1 * (q * q''⁻¹)⁻¹
            = q * (q''⁻¹ * p'.1.1 * q'') * q⁻¹ := by simp [mul_inv_rev, mul_assoc]
          _ = q * (q''⁻¹ * (q'' * p.1.1 * q''⁻¹) * q'') * q⁻¹ := by rw [h1]
          _ = q * p.1.1 * q⁻¹ := by simp [mul_assoc]
      · calc
          q * q''⁻¹ * p'.1.2 * (q * q''⁻¹)⁻¹
            = q * (q''⁻¹ * p'.1.2 * q'') * q⁻¹ := by simp [mul_inv_rev, mul_assoc]
          _ = q * (q''⁻¹ * (q'' * p.1.2 * q''⁻¹) * q'') * q⁻¹ := by rw [h2]
          _ = q * p.1.2 * q⁻¹ := by simp [mul_assoc]

theorem swap_mem_colorToConjClass_iff_eq_braidColorOp (p : braidPairs cs) (q : W)
    (c : BraidColor cs) :
    (⟨(q * p.1.2 * q⁻¹, q * p.1.1 * q⁻¹),
        conjBraidPairs_conj_mem cs q
          (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr p.2))⟩ :
        conjBraidPairs cs) ∈ colorToConjClass cs c ↔
      braidColorMk cs p = braidColorOp cs c := by
  have hswap :
      (⟨(q * p.1.2 * q⁻¹, q * p.1.1 * q⁻¹),
          conjBraidPairs_conj_mem cs q
            (braidPairs_subset_conjBraidPairs cs ((braidPairs_swap_iff cs).mpr p.2))⟩ :
          conjBraidPairs cs) =
        ⟨(⟨(q * p.1.1 * q⁻¹, q * p.1.2 * q⁻¹),
            conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2)⟩ :
            conjBraidPairs cs).1.swap,
          (conjBraidPairs_swap_iff cs).mpr
            (conjBraidPairs_conj_mem cs q (braidPairs_subset_conjBraidPairs cs p.2))⟩ :=
    rfl
  rw [hswap, mem_colorToConjClass_swap_iff, mem_colorToConjClass_iff_eq_braidColorMk]

theorem mem_colorToConjClass_conj_iff (c : BraidColor cs) (q : W) (r : conjBraidPairs cs) :
    (⟨(q * r.1.1 * q⁻¹, q * r.1.2 * q⁻¹),
        conjBraidPairs_conj_mem cs q r.2⟩ : conjBraidPairs cs) ∈ colorToConjClass cs c ↔
      r ∈ colorToConjClass cs c := by
  induction c using braidColor_ind cs with
  | mk p =>
    simp only [mem_colorToConjClass_mk_iff]
    constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨q⁻¹ * x, ?_, ?_⟩
      · calc
          q⁻¹ * x * p.1.1 * (q⁻¹ * x)⁻¹
            = q⁻¹ * (x * p.1.1 * x⁻¹) * q := by simp [mul_inv_rev, mul_assoc]
          _ = q⁻¹ * (q * r.1.1 * q⁻¹) * q := by rw [h1]
          _ = r.1.1 := by simp [mul_assoc]
      · calc
          q⁻¹ * x * p.1.2 * (q⁻¹ * x)⁻¹
            = q⁻¹ * (x * p.1.2 * x⁻¹) * q := by simp [mul_inv_rev, mul_assoc]
          _ = q⁻¹ * (q * r.1.2 * q⁻¹) * q := by rw [h2]
          _ = r.1.2 := by simp [mul_assoc]
    · rintro ⟨x, h1, h2⟩
      refine ⟨q * x, ?_, ?_⟩
      · rw [← h1]
        simp [mul_inv_rev, mul_assoc]
      · rw [← h2]
        simp [mul_inv_rev, mul_assoc]

end BraidPairs

section BraidMovesAndGraphs

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### Uniqueness of braid-move indices, simple braid moves, graphs, and cycles -/

private lemma getElem?_leftBraidWord_zero {i j : B} (hM : M i j ≠ 0) :
    (leftBraidWord M i j)[0]? = some i := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hM
  rw [leftBraidWord_def, hk, leftAlternatingWord_succ]
  rfl

private lemma getElem?_append_leftBraidWord {pre suf : List B} {i j : B} (hM : M i j ≠ 0) :
    (pre ++ leftBraidWord M i j ++ suf)[pre.length]? = some i := by
  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_append_left]
  · exact getElem?_leftBraidWord_zero hM
  · rw [length_leftBraidWord]
    exact Nat.pos_of_ne_zero hM

/-- Two genuine braid moves connecting the same pair of words `(a, b)` must act on the exact same
ordered pair of Coxeter indices `(i, j)`. -/
theorem IsBraidMoveAt.unique_indices {i j i' j' : B} {a b : List B}
    (h₁ : IsBraidMoveAt M i j a b) (h₂ : IsBraidMoveAt M i' j' a b) :
    i = i' ∧ j = j' := by
  obtain ⟨pre₂, suf₂, hij₂, hM₂, ha₂, hb₂⟩ := (isBraidMoveAt_iff M i' j' a b).mp h₂
  obtain ⟨pre₁, suf₁, hij₁, hM₁, rfl, hb₁⟩ := (isBraidMoveAt_iff M i j a b).mp h₁
  have hM₁' : M j i ≠ 0 := by rwa [M.symmetric]
  have hM₂' : M j' i' ≠ 0 := by rwa [M.symmetric]
  have hdiff₁ :
      (pre₁ ++ leftBraidWord M i j ++ suf₁)[pre₁.length]? ≠ b[pre₁.length]? := by
    rw [getElem?_append_leftBraidWord hM₁, hb₁, getElem?_append_leftBraidWord hM₁']
    exact fun h ↦ hij₁ (Option.some.inj h)
  have hdiff₂ :
      (pre₁ ++ leftBraidWord M i j ++ suf₁)[pre₂.length]? ≠ b[pre₂.length]? := by
    rw [ha₂, getElem?_append_leftBraidWord hM₂, hb₂, getElem?_append_leftBraidWord hM₂']
    exact fun h ↦ hij₂ (Option.some.inj h)
  have hlen_le₁ : pre₁.length ≤ pre₂.length := by
    by_contra hlt
    have hlt' : pre₂.length < pre₁.length := Nat.lt_of_not_ge hlt
    have heq₁ : (pre₁ ++ leftBraidWord M i j ++ suf₁)[pre₂.length]? = pre₁[pre₂.length]? := by
      rw [List.append_assoc]
      exact List.getElem?_append_left hlt'
    have heq₂ : b[pre₂.length]? = pre₁[pre₂.length]? := by
      rw [hb₁, List.append_assoc]
      exact List.getElem?_append_left hlt'
    exact hdiff₂ (heq₁.trans heq₂.symm)
  have hlen_le₂ : pre₂.length ≤ pre₁.length := by
    by_contra hlt
    have hlt' : pre₁.length < pre₂.length := Nat.lt_of_not_ge hlt
    have heq₁ : (pre₁ ++ leftBraidWord M i j ++ suf₁)[pre₁.length]? = pre₂[pre₁.length]? := by
      rw [ha₂, List.append_assoc]
      exact List.getElem?_append_left hlt'
    have heq₂ : b[pre₁.length]? = pre₂[pre₁.length]? := by
      rw [hb₂, List.append_assoc]
      exact List.getElem?_append_left hlt'
    exact hdiff₁ (heq₁.trans heq₂.symm)
  have hlen : pre₁.length = pre₂.length := le_antisymm hlen_le₁ hlen_le₂
  have hi : some i = some i' := by
    rw [← getElem?_append_leftBraidWord (pre := pre₁) (suf := suf₁) hM₁, hlen, ha₂,
      getElem?_append_leftBraidWord hM₂]
  have hj : some j = some j' := by
    rw [← getElem?_append_leftBraidWord (pre := pre₁) (suf := suf₁) hM₁', ← hb₁, hlen, hb₂,
      getElem?_append_leftBraidWord hM₂']
  exact ⟨Option.some.inj hi, Option.some.inj hj⟩

/-- Word `b` is obtained from `a` by an `(s, t)`-braid move (Definition 2.1) if `s = cs.simple i`
and `t = cs.simple j` for some index pair `(i, j)` satisfying `IsBraidMoveAt M i j a b`. -/
def IsSimpleBraidMove (cs : CoxeterSystem M W) (s t : W) (a b : List B) : Prop :=
  ∃ i j : B, cs.simple i = s ∧ cs.simple j = t ∧ IsBraidMoveAt M i j a b

theorem isSimpleBraidMove_iff (cs : CoxeterSystem M W) (s t : W) (a b : List B) :
    IsSimpleBraidMove cs s t a b ↔
      ∃ i j : B, cs.simple i = s ∧ cs.simple j = t ∧ IsBraidMoveAt M i j a b :=
  Iff.rfl

namespace IsSimpleBraidMove

theorem mem_braidPairs {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : (s, t) ∈ braidPairs cs := by
  obtain ⟨i, j, rfl, rfl, hij⟩ := h
  obtain ⟨_, _, hne, hM, _, _⟩ := (isBraidMoveAt_iff M i j a b).mp hij
  exact ⟨i, j, hne, hM, rfl⟩

theorem symm {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : IsSimpleBraidMove cs t s b a := by
  obtain ⟨i, j, hi, hj, hij⟩ := h
  exact ⟨j, i, hj, hi, hij.symm⟩

theorem isBraidMove {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : IsBraidMove M a b := by
  obtain ⟨_, _, _, _, hij⟩ := h
  exact hij.isBraidMove

theorem wordProd_eq {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : cs.wordProd a = cs.wordProd b :=
  h.isBraidMove.wordProd_eq cs

theorem length_eq {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : a.length = b.length :=
  h.isBraidMove.length_eq

theorem isReduced_iff {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : cs.IsReduced a ↔ cs.IsReduced b :=
  (BraidEquivalent.of_isBraidMove h.isBraidMove).isReduced_iff cs

theorem ne {cs : CoxeterSystem M W} {s t : W} {a b : List B}
    (h : IsSimpleBraidMove cs s t a b) : a ≠ b := by
  obtain ⟨_, _, _, _, hij⟩ := h
  exact hij.ne

theorem unique_pair {cs : CoxeterSystem M W} {s t s' t' : W} {a b : List B}
    (h₁ : IsSimpleBraidMove cs s t a b) (h₂ : IsSimpleBraidMove cs s' t' a b) :
    s = s' ∧ t = t' := by
  obtain ⟨i, j, rfl, rfl, hij₁⟩ := h₁
  obtain ⟨i', j', rfl, rfl, hij₂⟩ := h₂
  obtain ⟨rfl, rfl⟩ := hij₁.unique_indices hij₂
  exact ⟨rfl, rfl⟩

end IsSimpleBraidMove

/-- The subtype of arbitrary (not necessarily reduced) expressions spelling `w : W`. -/
abbrev Expression (cs : CoxeterSystem M W) (w : W) : Type _ :=
  {u : List B // cs.wordProd u = w}

/-- A directed color-`c` arc from reduced word `a` to reduced word `b` in the graph
$\mathcal{R}(w)$ (Definition 2.2). -/
def ReducedWordArc (cs : CoxeterSystem M W) {w : W} (a b : ReducedWord cs w)
    (c : BraidColor cs) : Prop :=
  ∃ p : braidPairs cs, braidColorMk cs p = c ∧ IsSimpleBraidMove cs p.1.1 p.1.2 a.1 b.1

theorem reducedWordArc_iff (cs : CoxeterSystem M W) {w : W} (a b : ReducedWord cs w)
    (c : BraidColor cs) :
    ReducedWordArc cs a b c ↔
      ∃ p : braidPairs cs, braidColorMk cs p = c ∧ IsSimpleBraidMove cs p.1.1 p.1.2 a.1 b.1 :=
  Iff.rfl

/-- A directed color-`c` arc from expression `a` to expression `b` in the graph
$\mathcal{E}(w)$ (Section 6). -/
def ExpressionArc (cs : CoxeterSystem M W) {w : W} (a b : Expression cs w)
    (c : BraidColor cs) : Prop :=
  ∃ p : braidPairs cs, braidColorMk cs p = c ∧ IsSimpleBraidMove cs p.1.1 p.1.2 a.1 b.1

theorem expressionArc_iff (cs : CoxeterSystem M W) {w : W} (a b : Expression cs w)
    (c : BraidColor cs) :
    ExpressionArc cs a b c ↔
      ∃ p : braidPairs cs, braidColorMk cs p = c ∧ IsSimpleBraidMove cs p.1.1 p.1.2 a.1 b.1 :=
  Iff.rfl

namespace ReducedWordArc

theorem symm {cs : CoxeterSystem M W} {w : W} {a b : ReducedWord cs w} {c : BraidColor cs}
    (h : ReducedWordArc cs a b c) : ReducedWordArc cs b a (braidColorOp cs c) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩, rfl, hp.symm⟩

theorem unique_color {cs : CoxeterSystem M W} {w : W} {a b : ReducedWord cs w}
    {c₁ c₂ : BraidColor cs} (h₁ : ReducedWordArc cs a b c₁)
    (h₂ : ReducedWordArc cs a b c₂) : c₁ = c₂ := by
  obtain ⟨p₁, rfl, hm₁⟩ := h₁
  obtain ⟨p₂, rfl, hm₂⟩ := h₂
  obtain ⟨h1, h2⟩ := hm₁.unique_pair hm₂
  have hp : p₁ = p₂ := Subtype.ext (Prod.ext h1 h2)
  rw [hp]

/-- Forgetting reducedness turns an arc in $\mathcal{R}(w)$ into an arc in $\mathcal{E}(w)$. -/
theorem toExpressionArc {cs : CoxeterSystem M W} {w : W} {a b : ReducedWord cs w}
    {c : BraidColor cs} (h : ReducedWordArc cs a b c) :
    ExpressionArc cs ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ c :=
  h

end ReducedWordArc

namespace ExpressionArc

theorem symm {cs : CoxeterSystem M W} {w : W} {a b : Expression cs w} {c : BraidColor cs}
    (h : ExpressionArc cs a b c) : ExpressionArc cs b a (braidColorOp cs c) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩, rfl, hp.symm⟩

theorem unique_color {cs : CoxeterSystem M W} {w : W} {a b : Expression cs w}
    {c₁ c₂ : BraidColor cs} (h₁ : ExpressionArc cs a b c₁)
    (h₂ : ExpressionArc cs a b c₂) : c₁ = c₂ := by
  obtain ⟨p₁, rfl, hm₁⟩ := h₁
  obtain ⟨p₂, rfl, hm₂⟩ := h₂
  obtain ⟨h1, h2⟩ := hm₁.unique_pair hm₂
  have hp : p₁ = p₂ := Subtype.ext (Prod.ext h1 h2)
  rw [hp]

end ExpressionArc

/-- A directed closed walk (cycle) in the edge-colored reduced-expression graph
$\mathcal{R}(w)$ (Definition 2.2). -/
structure ReducedWordCycle (cs : CoxeterSystem M W) (w : W) where
  /-- Number of arcs in the cycle. -/
  length : ℕ
  /-- Vertices along the cycle, indexed from `0` to `length`. -/
  vertex : Fin (length + 1) → ReducedWord cs w
  /-- Color of each directed arc `(vertex i.castSucc, vertex i.succ)`. -/
  color : Fin length → BraidColor cs
  /-- Closure condition: the last vertex equals the initial vertex. -/
  closed : vertex ⟨length, Nat.lt_succ_self length⟩ = vertex ⟨0, Nat.zero_lt_succ length⟩
  /-- Each consecutive pair of vertices is connected by an arc of the recorded color. -/
  arc : ∀ i : Fin length, ReducedWordArc cs (vertex i.castSucc) (vertex i.succ) (color i)

/-- A directed closed walk (cycle) in the edge-colored expression graph $\mathcal{E}(w)$
(Section 6). -/
structure ExpressionCycle (cs : CoxeterSystem M W) (w : W) where
  /-- Number of arcs in the cycle. -/
  length : ℕ
  /-- Vertices along the cycle, indexed from `0` to `length`. -/
  vertex : Fin (length + 1) → Expression cs w
  /-- Color of each directed arc `(vertex i.castSucc, vertex i.succ)`. -/
  color : Fin length → BraidColor cs
  /-- Closure condition: the last vertex equals the initial vertex. -/
  closed : vertex ⟨length, Nat.lt_succ_self length⟩ = vertex ⟨0, Nat.zero_lt_succ length⟩
  /-- Each consecutive pair of vertices is connected by an arc of the recorded color. -/
  arc : ∀ i : Fin length, ExpressionArc cs (vertex i.castSucc) (vertex i.succ) (color i)

namespace ReducedWordCycle

/-- Number of arcs in `C` colored `c`. -/
noncomputable def countColor {cs : CoxeterSystem M W} {w : W} (C : ReducedWordCycle cs w)
    (c : BraidColor cs) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin C.length ↦ C.color i = c)).card

/-- Number of arcs in `C` whose color belongs to `{c, braidColorOp cs c}`. -/
noncomputable def countColorPair {cs : CoxeterSystem M W} {w : W} (C : ReducedWordCycle cs w)
    (c : BraidColor cs) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun i : Fin C.length ↦ C.color i = c ∨ C.color i = braidColorOp cs c)).card

theorem countColor_eq_sum {cs : CoxeterSystem M W} {w : W} [DecidableEq (BraidColor cs)]
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    C.countColor c = ∑ i : Fin C.length, if C.color i = c then 1 else 0 := by
  rw [countColor, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : C.color i = c <;> simp [h]

theorem countColorPair_eq_add_of_ne {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) {c : BraidColor cs} (hne : c ≠ braidColorOp cs c) :
    C.countColorPair c = C.countColor c + C.countColor (braidColorOp cs c) := by
  classical
  rw [countColorPair, countColor, countColor, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  exact hne (h1.symm.trans h2)

theorem countColorPair_eq_of_eq {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) {c : BraidColor cs} (heq : c = braidColorOp cs c) :
    C.countColorPair c = C.countColor c := by
  classical
  rw [countColorPair, countColor]
  congr 1
  ext i
  simp [← heq]

/-- View a directed cycle in $\mathcal{R}(w)$ as a directed cycle in $\mathcal{E}(w)$ by
forgetting reducedness of the vertices. -/
@[expose] def toExpressionCycle {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) : ExpressionCycle cs w where
  length := C.length
  vertex i := ⟨(C.vertex i).1, (C.vertex i).2.2⟩
  color := C.color
  closed := by simp [C.closed]
  arc i := (C.arc i).toExpressionArc

@[simp]
theorem toExpressionCycle_length {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) : C.toExpressionCycle.length = C.length :=
  rfl

@[simp]
theorem toExpressionCycle_color {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) : C.toExpressionCycle.color = C.color :=
  rfl

end ReducedWordCycle

namespace ExpressionCycle

/-- Number of arcs in `C` colored `c`. -/
noncomputable def countColor {cs : CoxeterSystem M W} {w : W} (C : ExpressionCycle cs w)
    (c : BraidColor cs) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin C.length ↦ C.color i = c)).card

/-- Number of arcs in `C` whose color belongs to `{c, braidColorOp cs c}`. -/
noncomputable def countColorPair {cs : CoxeterSystem M W} {w : W} (C : ExpressionCycle cs w)
    (c : BraidColor cs) : ℕ := by
  classical
  exact (Finset.univ.filter
    (fun i : Fin C.length ↦ C.color i = c ∨ C.color i = braidColorOp cs c)).card

theorem countColor_eq_sum {cs : CoxeterSystem M W} {w : W} [DecidableEq (BraidColor cs)]
    (C : ExpressionCycle cs w) (c : BraidColor cs) :
    C.countColor c = ∑ i : Fin C.length, if C.color i = c then 1 else 0 := by
  rw [countColor, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : C.color i = c <;> simp [h]

theorem countColorPair_eq_add_of_ne {cs : CoxeterSystem M W} {w : W}
    (C : ExpressionCycle cs w) {c : BraidColor cs} (hne : c ≠ braidColorOp cs c) :
    C.countColorPair c = C.countColor c + C.countColor (braidColorOp cs c) := by
  classical
  rw [countColorPair, countColor, countColor, Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro i _ h1 h2
  exact hne (h1.symm.trans h2)

theorem countColorPair_eq_of_eq {cs : CoxeterSystem M W} {w : W}
    (C : ExpressionCycle cs w) {c : BraidColor cs} (heq : c = braidColorOp cs c) :
    C.countColorPair c = C.countColor c := by
  classical
  rw [countColorPair, countColor]
  congr 1
  ext i
  simp [← heq]

end ExpressionCycle

namespace ReducedWordCycle

@[simp]
theorem toExpressionCycle_countColor {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    C.toExpressionCycle.countColor c = C.countColor c := by
  rfl

@[simp]
theorem toExpressionCycle_countColorPair {cs : CoxeterSystem M W} {w : W}
    (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    C.toExpressionCycle.countColorPair c = C.countColorPair c := by
  rfl

end ReducedWordCycle

end BraidMovesAndGraphs

section BisetDihedralRho

/-! ### W-biset actions on group words, dihedral subgroups, and reflection words -/

/-- Left multiplication action of `q : W` on a word `l : List W` (Definition 3.1). -/
@[expose] def leftMulWord {W : Type*} [Mul W] (q : W) (l : List W) : List W :=
  l.map (q * ·)

theorem leftMulWord_def {W : Type*} [Mul W] (q : W) (l : List W) :
    leftMulWord q l = l.map (q * ·) :=
  rfl

@[simp]
theorem leftMulWord_nil {W : Type*} [Mul W] (q : W) : leftMulWord q [] = [] :=
  rfl

@[simp]
theorem leftMulWord_cons {W : Type*} [Mul W] (q x : W) (l : List W) :
    leftMulWord q (x :: l) = (q * x) :: leftMulWord q l :=
  rfl

@[simp]
theorem leftMulWord_append {W : Type*} [Mul W] (q : W) (l₁ l₂ : List W) :
    leftMulWord q (l₁ ++ l₂) = leftMulWord q l₁ ++ leftMulWord q l₂ :=
  List.map_append

@[simp]
theorem length_leftMulWord {W : Type*} [Mul W] (q : W) (l : List W) :
    (leftMulWord q l).length = l.length :=
  List.length_map _

@[simp]
theorem leftMulWord_reverse {W : Type*} [Mul W] (q : W) (l : List W) :
    (leftMulWord q l).reverse = leftMulWord q l.reverse :=
  (List.map_reverse).symm

@[simp]
theorem leftMulWord_one {W : Type*} [MulOneClass W] (l : List W) :
    leftMulWord (1 : W) l = l := by
  simp [leftMulWord]

@[simp]
theorem leftMulWord_mul {W : Type*} [Semigroup W] (q₁ q₂ : W) (l : List W) :
    leftMulWord (q₁ * q₂) l = leftMulWord q₁ (leftMulWord q₂ l) := by
  simp [leftMulWord, List.map_map, Function.comp_def, mul_assoc]

theorem mem_leftMulWord_iff {W : Type*} [Mul W] {q x : W} {l : List W} :
    x ∈ leftMulWord q l ↔ ∃ y ∈ l, q * y = x := by
  simp [leftMulWord]

theorem getElem_leftMulWord {W : Type*} [Mul W] (q : W) (l : List W) (k : ℕ)
    (hk : k < l.length) :
    (leftMulWord q l)[k]'(by simpa using hk) = q * l[k] := by
  simp [leftMulWord]

/-- Right multiplication action of `q : W` on a word `l : List W` (Definition 3.1). -/
@[expose] def rightMulWord {W : Type*} [Mul W] (l : List W) (q : W) : List W :=
  l.map (· * q)

theorem rightMulWord_def {W : Type*} [Mul W] (l : List W) (q : W) :
    rightMulWord l q = l.map (· * q) :=
  rfl

@[simp]
theorem rightMulWord_nil {W : Type*} [Mul W] (q : W) : rightMulWord [] q = [] :=
  rfl

@[simp]
theorem rightMulWord_cons {W : Type*} [Mul W] (x : W) (l : List W) (q : W) :
    rightMulWord (x :: l) q = (x * q) :: rightMulWord l q :=
  rfl

@[simp]
theorem rightMulWord_append {W : Type*} [Mul W] (l₁ l₂ : List W) (q : W) :
    rightMulWord (l₁ ++ l₂) q = rightMulWord l₁ q ++ rightMulWord l₂ q :=
  List.map_append

@[simp]
theorem length_rightMulWord {W : Type*} [Mul W] (l : List W) (q : W) :
    (rightMulWord l q).length = l.length :=
  List.length_map _

@[simp]
theorem rightMulWord_reverse {W : Type*} [Mul W] (l : List W) (q : W) :
    (rightMulWord l q).reverse = rightMulWord l.reverse q :=
  (List.map_reverse).symm

@[simp]
theorem rightMulWord_one {W : Type*} [MulOneClass W] (l : List W) :
    rightMulWord l (1 : W) = l := by
  simp [rightMulWord]

@[simp]
theorem rightMulWord_mul {W : Type*} [Semigroup W] (l : List W) (q₁ q₂ : W) :
    rightMulWord l (q₁ * q₂) = rightMulWord (rightMulWord l q₁) q₂ := by
  simp [rightMulWord, List.map_map, Function.comp_def, mul_assoc]

theorem mem_rightMulWord_iff {W : Type*} [Mul W] {q x : W} {l : List W} :
    x ∈ rightMulWord l q ↔ ∃ y ∈ l, y * q = x := by
  simp [rightMulWord]

theorem getElem_rightMulWord {W : Type*} [Mul W] (l : List W) (q : W) (k : ℕ)
    (hk : k < l.length) :
    (rightMulWord l q)[k]'(by simpa using hk) = l[k] * q := by
  simp [rightMulWord]

/-- Letterwise conjugation of a word `l : List W` by `q : W`. -/
@[expose] def conjWord {W : Type*} [Group W] (q : W) (l : List W) : List W :=
  l.map (fun x ↦ q * x * q⁻¹)

theorem conjWord_def {W : Type*} [Group W] (q : W) (l : List W) :
    conjWord q l = l.map (fun x ↦ q * x * q⁻¹) :=
  rfl

@[simp]
theorem rightMulWord_leftMulWord_inv {W : Type*} [Group W] (q : W) (l : List W) :
    rightMulWord (leftMulWord q l) q⁻¹ = conjWord q l := by
  simp [rightMulWord, leftMulWord, conjWord, List.map_map, Function.comp_def]

theorem conjWord_eq_map_conj {W : Type*} [Group W] (q : W) (l : List W) :
    conjWord q l = l.map (MulAut.conj q) :=
  rfl

@[simp]
theorem conjWord_nil {W : Type*} [Group W] (q : W) : conjWord q [] = [] :=
  rfl

@[simp]
theorem conjWord_cons {W : Type*} [Group W] (q x : W) (l : List W) :
    conjWord q (x :: l) = (q * x * q⁻¹) :: conjWord q l :=
  rfl

@[simp]
theorem conjWord_append {W : Type*} [Group W] (q : W) (l₁ l₂ : List W) :
    conjWord q (l₁ ++ l₂) = conjWord q l₁ ++ conjWord q l₂ :=
  List.map_append

@[simp]
theorem length_conjWord {W : Type*} [Group W] (q : W) (l : List W) :
    (conjWord q l).length = l.length :=
  List.length_map _

@[simp]
theorem conjWord_reverse {W : Type*} [Group W] (q : W) (l : List W) :
    (conjWord q l).reverse = conjWord q l.reverse :=
  (List.map_reverse).symm

@[simp]
theorem conjWord_one {W : Type*} [Group W] (l : List W) :
    conjWord (1 : W) l = l := by
  simp [conjWord]

@[simp]
theorem conjWord_mul {W : Type*} [Group W] (q₁ q₂ : W) (l : List W) :
    conjWord (q₁ * q₂) l = conjWord q₁ (conjWord q₂ l) := by
  simp [conjWord, List.map_map, Function.comp_def, mul_inv_rev, mul_assoc]

@[simp]
theorem conjWord_inv_conjWord {W : Type*} [Group W] (q : W) (l : List W) :
    conjWord q⁻¹ (conjWord q l) = l := by
  rw [← conjWord_mul, inv_mul_cancel, conjWord_one]

@[simp]
theorem conjWord_conjWord_inv {W : Type*} [Group W] (q : W) (l : List W) :
    conjWord q (conjWord q⁻¹ l) = l := by
  rw [← conjWord_mul, mul_inv_cancel, conjWord_one]

theorem mem_conjWord_iff {W : Type*} [Group W] {q x : W} {l : List W} :
    x ∈ conjWord q l ↔ ∃ y ∈ l, q * y * q⁻¹ = x := by
  simp [conjWord]

theorem getElem_conjWord {W : Type*} [Group W] (q : W) (l : List W) (k : ℕ)
    (hk : k < l.length) :
    (conjWord q l)[k]'(by simpa using hk) = q * l[k] * q⁻¹ := by
  simp [conjWord]

theorem conjWord_sublist_iff {W : Type*} [Group W] (q : W) {l₁ l₂ : List W} :
    conjWord q l₁ <+ conjWord q l₂ ↔ l₁ <+ l₂ := by
  constructor
  · intro h
    have h' : conjWord q⁻¹ (conjWord q l₁) <+ conjWord q⁻¹ (conjWord q l₂) :=
      h.map (fun x ↦ q⁻¹ * x * q⁻¹⁻¹)
    simpa using h'
  · intro h
    exact h.map (fun x ↦ q * x * q⁻¹)

/-- The dihedral subgroup $D_{s,t} = \langle s, t \rangle \le W$ generated by `s` and `t`
(Definition 3.2). -/
@[expose] def dihedralSubgroup {W : Type*} [Group W] (s t : W) : Subgroup W :=
  Subgroup.closure ({s, t} : Set W)

theorem dihedralSubgroup_def {W : Type*} [Group W] (s t : W) :
    dihedralSubgroup s t = Subgroup.closure ({s, t} : Set W) :=
  rfl

theorem left_mem_dihedralSubgroup {W : Type*} [Group W] (s t : W) :
    s ∈ dihedralSubgroup s t :=
  Subgroup.subset_closure (by simp)

theorem right_mem_dihedralSubgroup {W : Type*} [Group W] (s t : W) :
    t ∈ dihedralSubgroup s t :=
  Subgroup.subset_closure (by simp)

theorem dihedralSubgroup_le_iff {W : Type*} [Group W] {s t : W} {H : Subgroup W} :
    dihedralSubgroup s t ≤ H ↔ s ∈ H ∧ t ∈ H := by
  rw [dihedralSubgroup, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, SetLike.mem_coe]

/-- Symmetry of the dihedral subgroup $D_{s,t} = D_{t,s}$. -/
theorem dihedralSubgroup_comm {W : Type*} [Group W] (s t : W) :
    dihedralSubgroup s t = dihedralSubgroup t s := by
  rw [dihedralSubgroup, Set.pair_comm, ← dihedralSubgroup]

/-- For simple reflections `cs.simple i` and `cs.simple j`, `dihedralSubgroup` coincides with the
rank-two standard parabolic subgroup `cs.parabolic {i, j}`. -/
theorem dihedralSubgroup_eq_parabolic {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) :
    dihedralSubgroup (cs.simple i) (cs.simple j) = cs.parabolic {i, j} := by
  apply le_antisymm
  · rw [dihedralSubgroup_le_iff]
    exact ⟨cs.simple_mem_parabolic (by simp), cs.simple_mem_parabolic (by simp)⟩
  · rw [cs.parabolic_le_iff]
    intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | hk'
    · exact left_mem_dihedralSubgroup _ _
    · rw [Set.mem_singleton_iff.mp hk']
      exact right_mem_dihedralSubgroup _ _

/-- Conjugating the generators conjugates the dihedral subgroup. -/
theorem dihedralSubgroup_conj {W : Type*} [Group W] (q s t : W) :
    dihedralSubgroup (q * s * q⁻¹) (q * t * q⁻¹) =
      (dihedralSubgroup s t).map (MulAut.conj q).toMonoidHom := by
  rw [dihedralSubgroup, dihedralSubgroup, MonoidHom.map_closure, MulEquiv.coe_toMonoidHom,
    Set.image_pair]
  rfl

/-- The alternating reflection word $\rho_{s,t} = ((st)^0 s, (st)^1 s, \dots, (st)^{m-1} s)$
where `m = orderOf (s * t)` (Definition 3.2). -/
@[expose] noncomputable def rhoWord {W : Type*} [Group W] (s t : W) : List W :=
  (List.range (orderOf (s * t))).map (fun k ↦ (s * t) ^ k * s)

theorem rhoWord_def {W : Type*} [Group W] (s t : W) :
    rhoWord s t = (List.range (orderOf (s * t))).map (fun k ↦ (s * t) ^ k * s) :=
  rfl

@[simp]
theorem length_rhoWord {W : Type*} [Group W] (s t : W) :
    (rhoWord s t).length = orderOf (s * t) := by
  simp [rhoWord]

theorem getElem_rhoWord {W : Type*} [Group W] (s t : W) (k : ℕ) (hk : k < orderOf (s * t)) :
    (rhoWord s t)[k]'(by simpa using hk) = (s * t) ^ k * s := by
  simp [rhoWord]

theorem mem_rhoWord_iff {W : Type*} [Group W] {s t x : W} :
    x ∈ rhoWord s t ↔ ∃ k < orderOf (s * t), (s * t) ^ k * s = x := by
  simp [rhoWord]

/-- Conjugating every entry of `rhoWord s t` by `q` gives `rhoWord (q * s * q⁻¹) (q * t * q⁻¹)`. -/
theorem conjWord_rhoWord {W : Type*} [Group W] (q s t : W) :
    conjWord q (rhoWord s t) = rhoWord (q * s * q⁻¹) (q * t * q⁻¹) := by
  have hst : (q * s * q⁻¹) * (q * t * q⁻¹) = MulAut.conj q (s * t) := by
    simp [MulAut.conj_apply, mul_assoc]
  have hord : orderOf ((q * s * q⁻¹) * (q * t * q⁻¹)) = orderOf (s * t) := by
    rw [hst, MulEquiv.orderOf_eq]
  rw [conjWord, rhoWord, rhoWord, hord, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  calc
    q * ((s * t) ^ k * s) * q⁻¹
      = MulAut.conj q ((s * t) ^ k * s) := rfl
    _ = (MulAut.conj q (s * t)) ^ k * MulAut.conj q s := by rw [map_mul, map_pow]
    _ = ((q * s * q⁻¹) * (q * t * q⁻¹)) ^ k * (q * s * q⁻¹) := by
        rw [← hst]; rfl

theorem rhoWord_head?_eq {W : Type*} [Group W] {s t : W} (hord : orderOf (s * t) ≠ 0) :
    (rhoWord s t).head? = some s := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hord
  rw [rhoWord, hm, List.range_succ_eq_map]
  simp

/-- The first entry of `rhoWord s t` is `s` whenever `orderOf (s * t) ≠ 0`. -/
theorem rhoWord_head_eq {W : Type*} [Group W] {s t : W} (hord : orderOf (s * t) ≠ 0) :
    (rhoWord s t).head (by simp [rhoWord, hord]) = s := by
  rw [← Option.some_inj, ← List.head?_eq_some_head (by simp [rhoWord, hord])]
  exact rhoWord_head?_eq hord

theorem rhoWord_getLast?_eq {W : Type*} [Group W] {s t : W} (ht : t * t = 1)
    (hord : orderOf (s * t) ≠ 0) :
    (rhoWord s t).getLast? = some t := by
  have hne : rhoWord s t ≠ [] := by simp [rhoWord, hord]
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  have hlen : (rhoWord s t).length - 1 < orderOf (s * t) := by
    rw [length_rhoWord]
    exact Nat.sub_lt (Nat.pos_of_ne_zero hord) Nat.zero_lt_one
  rw [getElem_rhoWord s t ((rhoWord s t).length - 1) hlen, length_rhoWord]
  have hpow : (s * t) ^ (orderOf (s * t) - 1) * s * t = 1 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hord),
      pow_orderOf_eq_one]
  congr 1
  calc
    (s * t) ^ (orderOf (s * t) - 1) * s
      = (s * t) ^ (orderOf (s * t) - 1) * s * (t * t) := by rw [ht, mul_one]
    _ = ((s * t) ^ (orderOf (s * t) - 1) * s * t) * t := by simp [mul_assoc]
    _ = t := by rw [hpow, one_mul]

/-- When `t` is an involution and `orderOf (s * t) ≠ 0`, the last entry of `rhoWord s t`
is `t`. -/
theorem rhoWord_getLast_eq {W : Type*} [Group W] {s t : W} (ht : t * t = 1)
    (hord : orderOf (s * t) ≠ 0) :
    (rhoWord s t).getLast (by simp [rhoWord, hord]) = t := by
  rw [← Option.some_inj, ← List.getLast?_eq_some_getLast (by simp [rhoWord, hord])]
  exact rhoWord_getLast?_eq ht hord

/-- When `orderOf (s * t) ≠ 0`, `s` appears in `rhoWord s t`. -/
theorem left_mem_rhoWord {W : Type*} [Group W] {s t : W} (hord : orderOf (s * t) ≠ 0) :
    s ∈ rhoWord s t :=
  List.mem_of_mem_head? (rhoWord_head?_eq hord)

/-- When `t` is an involution and `orderOf (s * t) ≠ 0`, `t` appears in `rhoWord s t`. -/
theorem right_mem_rhoWord {W : Type*} [Group W] {s t : W} (ht : t * t = 1)
    (hord : orderOf (s * t) ≠ 0) :
    t ∈ rhoWord s t :=
  List.mem_of_mem_getLast? (rhoWord_getLast?_eq ht hord)

end BisetDihedralRho

section HasVector

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Subword indicators, free Z-module vectors, and coordinate sums -/

/-- Indicator $\mathrm{has}_{p}\,\overrightarrow{a} \in \{0, 1\} \subseteq \mathbb{Z}$ recording
whether $\rho_{p.1, p.2}$ appears as a subword of $\mathrm{Invs}\,\overrightarrow{a}$
(Definition 4.1(a)). -/
noncomputable def hasSubword (p : conjBraidPairs cs) (a : List B) : ℤ := by
  classical
  exact if rhoWord p.1.1 p.1.2 <+ cs.leftInvSeq a then 1 else 0

theorem hasSubword_eq_one_iff (p : conjBraidPairs cs) (a : List B) :
    hasSubword cs p a = 1 ↔ rhoWord p.1.1 p.1.2 <+ cs.leftInvSeq a := by
  classical
  unfold hasSubword
  split_ifs with h
  · simp [h]
  · simp [h]

theorem hasSubword_eq_zero_iff (p : conjBraidPairs cs) (a : List B) :
    hasSubword cs p a = 0 ↔ ¬ (rhoWord p.1.1 p.1.2 <+ cs.leftInvSeq a) := by
  classical
  unfold hasSubword
  split_ifs with h
  · simp [h]
  · simp [h]

theorem hasSubword_mem_zero_one (p : conjBraidPairs cs) (a : List B) :
    hasSubword cs p a = 0 ∨ hasSubword cs p a = 1 := by
  classical
  unfold hasSubword
  split_ifs <;> simp

private lemma finite_mem_list {α : Type*} (l : List α) : {x : α | x ∈ l}.Finite := by
  induction l with
  | nil =>
    have h : {x : α | x ∈ ([] : List α)} = ∅ := by ext; simp
    rw [h]
    exact Set.finite_empty
  | cons a l ih =>
    have h : {x : α | x ∈ a :: l} = insert a {x : α | x ∈ l} := by ext; simp
    rw [h]
    exact ih.insert a

/-- Only finitely many pairs `p : conjBraidPairs cs` have `hasSubword cs p a ≠ 0`, since both
coordinates of `p` must appear in the finite list `cs.leftInvSeq a`. -/
theorem finite_support_hasSubword (a : List B) :
    (Function.support (fun p : conjBraidPairs cs ↦ hasSubword cs p a)).Finite := by
  have hfin : {p : conjBraidPairs cs |
      p.1.1 ∈ cs.leftInvSeq a ∧ p.1.2 ∈ cs.leftInvSeq a}.Finite :=
    ((finite_mem_list (cs.leftInvSeq a)).prod (finite_mem_list (cs.leftInvSeq a))).preimage
      Subtype.val_injective.injOn
  refine hfin.subset fun p hp ↦ ?_
  have hsub : rhoWord p.1.1 p.1.2 <+ cs.leftInvSeq a := by
    by_contra hnot
    exact hp ((hasSubword_eq_zero_iff cs p a).mpr hnot)
  have ht : p.1.2 * p.1.2 = 1 := (conjBraidPairs_isReflection_right cs p.2).mul_self
  have hord : orderOf (p.1.1 * p.1.2) ≠ 0 := conjBraidPairs_orderOf_ne_zero cs p.2
  exact ⟨hsub.subset (left_mem_rhoWord hord), hsub.subset (right_mem_rhoWord ht hord)⟩

/-- The element $\mathrm{Has}\,\overrightarrow{a} \in \mathbb{Z}[\mathfrak{N}]$ whose
`p`-coordinate is `hasSubword cs p a` (Definition 4.1(b)). -/
noncomputable def hasVec (a : List B) : conjBraidPairs cs →₀ ℤ :=
  Finsupp.ofSupportFinite (fun p ↦ hasSubword cs p a) (finite_support_hasSubword cs a)

@[simp]
theorem hasVec_apply (a : List B) (p : conjBraidPairs cs) :
    hasVec cs a p = hasSubword cs p a := by
  rfl

/-- The sum $\mathrm{coord}_N\,z$ of the coordinates of `z : conjBraidPairs cs →₀ ℤ` over a
subset `N ⊆ conjBraidPairs cs` (Section 5). -/
noncomputable def coordSum (N : Set (conjBraidPairs cs)) (z : conjBraidPairs cs →₀ ℤ) : ℤ := by
  classical
  exact z.sum (fun p c ↦ if p ∈ N then c else 0)

theorem coordSum_def (N : Set (conjBraidPairs cs)) (z : conjBraidPairs cs →₀ ℤ) :
    coordSum cs N z = by classical exact z.sum (fun p c ↦ if p ∈ N then c else 0) := by
  rfl

@[simp]
theorem coordSum_zero (N : Set (conjBraidPairs cs)) :
    coordSum cs N 0 = 0 := by
  classical
  rw [coordSum_def, Finsupp.sum_zero_index]

theorem coordSum_add (N : Set (conjBraidPairs cs)) (z₁ z₂ : conjBraidPairs cs →₀ ℤ) :
    coordSum cs N (z₁ + z₂) = coordSum cs N z₁ + coordSum cs N z₂ := by
  classical
  rw [coordSum_def, coordSum_def, coordSum_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp)
    (fun _ c₁ c₂ ↦ by split_ifs <;> simp)

theorem coordSum_neg (N : Set (conjBraidPairs cs)) (z : conjBraidPairs cs →₀ ℤ) :
    coordSum cs N (-z) = -coordSum cs N z := by
  have h : coordSum cs N (-z) + coordSum cs N z = 0 := by
    rw [← coordSum_add, neg_add_cancel, coordSum_zero]
  exact eq_neg_of_add_eq_zero_left h

theorem coordSum_sub (N : Set (conjBraidPairs cs)) (z₁ z₂ : conjBraidPairs cs →₀ ℤ) :
    coordSum cs N (z₁ - z₂) = coordSum cs N z₁ - coordSum cs N z₂ := by
  rw [sub_eq_add_neg, coordSum_add, coordSum_neg, sub_eq_add_neg]

theorem coordSum_single (N : Set (conjBraidPairs cs)) (p : conjBraidPairs cs) (k : ℤ) :
    coordSum cs N (Finsupp.single p k) = by classical exact if p ∈ N then k else 0 := by
  classical
  rw [coordSum_def, Finsupp.sum_single_index (by split_ifs <;> rfl)]

@[simp]
theorem coordSum_single_of_mem {N : Set (conjBraidPairs cs)} {p : conjBraidPairs cs}
    (hp : p ∈ N) (k : ℤ) :
    coordSum cs N (Finsupp.single p k) = k := by
  rw [coordSum_single]
  classical
  simp [hp]

@[simp]
theorem coordSum_single_of_notMem {N : Set (conjBraidPairs cs)} {p : conjBraidPairs cs}
    (hp : p ∉ N) (k : ℤ) :
    coordSum cs N (Finsupp.single p k) = 0 := by
  rw [coordSum_single]
  classical
  simp [hp]

theorem coordSum_finset_sum {ι : Type*} (N : Set (conjBraidPairs cs)) (s : Finset ι)
    (f : ι → conjBraidPairs cs →₀ ℤ) :
    coordSum cs N (∑ i ∈ s, f i) = ∑ i ∈ s, coordSum cs N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coordSum_add, ih]

end HasVector

end Papers.arxiv_1603_03138
