module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1603_03138.Defs

/-!
# Open Conjectures and the Spin Extension Group

This module formalizes Section 6 ("Open questions": Conjecture 6.1, Conjecture 6.2, Equation (20),
and the conditional implication Conjecture 6.2 $\Rightarrow$ Conjecture 6.1(b)) of Alexander
Postnikov and Darij Grinberg, *Proof of a conjecture of Bergeron, Ceballos and Labbé*
(`arXiv:1603.03138v6`, `bcl.tex`, dated October 25, 2017 with corrections June 13, 2026; published
in *New York Journal of Mathematics*, Vol. 23 (2017), pp. 1581–1610), for an arbitrary Coxeter
system `cs : CoxeterSystem M W` without finiteness assumptions on `B` or `W`.

## Main definitions and results

* **Conjecture 6.1**: `Papers.arxiv_1603_03138.ExpressionColorSymmetry`,
  `Papers.arxiv_1603_03138.ExpressionColorParity`,
  `Papers.arxiv_1603_03138.ExpressionCycleConjecture`.
* **Conjecture 6.2 & Equation (20)**: `Papers.arxiv_1603_03138.spinRelSet`,
  `Papers.arxiv_1603_03138.SpinExtension`, `Papers.arxiv_1603_03138.spinGen`,
  `Papers.arxiv_1603_03138.spinQ`, `Papers.arxiv_1603_03138.spinProj`,
  `Papers.arxiv_1603_03138.spinIncl`, `Papers.arxiv_1603_03138.spinProj_surjective`,
  `Papers.arxiv_1603_03138.ker_spinProj_eq_range_spinIncl`,
  `Papers.arxiv_1603_03138.spinIncl_injective_iff`,
  `Papers.arxiv_1603_03138.natCard_ker_spinProj_eq_two_iff`,
  `Papers.arxiv_1603_03138.SpinExtensionExactConjecture`,
  `Papers.arxiv_1603_03138.spinExtensionExactConjecture_iff_spinQ_ne_one`,
  `Papers.arxiv_1603_03138.spinExtensionExactConjecture_iff_natCard_ker_eq_two`.
* **Conditional implication (Section 6)**: `Papers.arxiv_1603_03138.spinWordProd`,
  `Papers.arxiv_1603_03138.spinExpressionSign`,
  `Papers.arxiv_1603_03138.spinExpressionSign_of_isSimpleBraidMove`,
  `Papers.arxiv_1603_03138.expressionColorParity_of_spinExtensionExactConjecture`,
  `Papers.arxiv_1603_03138.reducedWordCycle_even_countColorPair_of_spinExtensionExactConjecture`.
-/

public section

namespace Papers.arxiv_1603_03138

open CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

section ExpressionConjecture

/-! ### Arbitrary-expression cycles -/

/-- Conjecture 6.1(a): in every directed cycle in the arbitrary-expression graph $\mathcal{E}(w)$,
each color `c` and its opposite color `braidColorOp cs c` occur equally many times. -/
def ExpressionColorSymmetry (cs : CoxeterSystem M W) : Prop :=
  ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
    C.countColor c = C.countColor (braidColorOp cs c)

theorem expressionColorSymmetry_def (cs : CoxeterSystem M W) :
    ExpressionColorSymmetry cs =
      ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
        C.countColor c = C.countColor (braidColorOp cs c) := by
  rfl

theorem expressionColorSymmetry_iff (cs : CoxeterSystem M W) :
    ExpressionColorSymmetry cs ↔
      ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
        C.countColor c = C.countColor (braidColorOp cs c) := by
  rfl

/-- Conjecture 6.1(b): in every directed cycle in the arbitrary-expression graph $\mathcal{E}(w)$,
the number of arcs whose color belongs to `{c, braidColorOp cs c}` is even. -/
def ExpressionColorParity (cs : CoxeterSystem M W) : Prop :=
  ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
    Even (C.countColorPair c)

theorem expressionColorParity_def (cs : CoxeterSystem M W) :
    ExpressionColorParity cs =
      ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
        Even (C.countColorPair c) := by
  rfl

theorem expressionColorParity_iff (cs : CoxeterSystem M W) :
    ExpressionColorParity cs ↔
      ∀ (w : W) (C : ExpressionCycle cs w) (c : BraidColor cs),
        Even (C.countColorPair c) := by
  rfl

/-- Conjecture 6.1: color symmetry and color-pair parity for every directed cycle in the
arbitrary-expression graph $\mathcal{E}(w)$. -/
def ExpressionCycleConjecture (cs : CoxeterSystem M W) : Prop :=
  ExpressionColorSymmetry cs ∧ ExpressionColorParity cs

theorem expressionCycleConjecture_def (cs : CoxeterSystem M W) :
    ExpressionCycleConjecture cs =
      (ExpressionColorSymmetry cs ∧ ExpressionColorParity cs) := by
  rfl

theorem expressionCycleConjecture_iff (cs : CoxeterSystem M W) :
    ExpressionCycleConjecture cs ↔
      ExpressionColorSymmetry cs ∧ ExpressionColorParity cs := by
  rfl

end ExpressionConjecture

section SpinExtensionGroup

/-! ### The spin extension group $W'$ and its canonical exact-sequence maps -/

/-- The defining relators of the spin extension group $W'$ on generators `Option B`, where
`some i` represents the simple reflection `cs.simple i` and `none` represents the central
involution `q` (Conjecture 6.2). -/
def spinRelSet (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    Set (FreeGroup (Option B)) :=
  {r | (∃ i : B, r = (FreeGroup.of (some i)) ^ 2) ∨
       r = (FreeGroup.of (none : Option B)) ^ 2 ∨
       (∃ i : B, r = FreeGroup.of none * FreeGroup.of (some i) *
         (FreeGroup.of (some i) * FreeGroup.of none)⁻¹) ∨
       (∃ (i j : B) (hij : i ≠ j) (hM : M i j ≠ 0),
         r = (FreeGroup.of (some i) * FreeGroup.of (some j)) ^ (M i j) *
           (if cSign ⟨(cs.simple i, cs.simple j),
             (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
           then (1 : FreeGroup (Option B))
           else FreeGroup.of none)⁻¹)}

theorem spinRelSet_def (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinRelSet cs cSign =
      {r | (∃ i : B, r = (FreeGroup.of (some i)) ^ 2) ∨
           r = (FreeGroup.of (none : Option B)) ^ 2 ∨
           (∃ i : B, r = FreeGroup.of none * FreeGroup.of (some i) *
             (FreeGroup.of (some i) * FreeGroup.of none)⁻¹) ∨
           (∃ (i j : B) (hij : i ≠ j) (hM : M i j ≠ 0),
             r = (FreeGroup.of (some i) * FreeGroup.of (some j)) ^ (M i j) *
               (if cSign ⟨(cs.simple i, cs.simple j),
                 (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
               then (1 : FreeGroup (Option B))
               else FreeGroup.of none)⁻¹)} := by
  rfl

theorem mem_spinRelSet_iff (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (r : FreeGroup (Option B)) :
    r ∈ spinRelSet cs cSign ↔
      (∃ i : B, r = (FreeGroup.of (some i)) ^ 2) ∨
      r = (FreeGroup.of (none : Option B)) ^ 2 ∨
      (∃ i : B, r = FreeGroup.of none * FreeGroup.of (some i) *
        (FreeGroup.of (some i) * FreeGroup.of none)⁻¹) ∨
      (∃ (i j : B) (hij : i ≠ j) (hM : M i j ≠ 0),
        r = (FreeGroup.of (some i) * FreeGroup.of (some j)) ^ (M i j) *
          (if cSign ⟨(cs.simple i, cs.simple j),
            (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
          then (1 : FreeGroup (Option B))
          else FreeGroup.of none)⁻¹) := by
  rfl

/-- The spin extension group $W'$ of `cs` associated to a sign assignment `cSign`. -/
abbrev SpinExtension (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) : Type _ :=
  PresentedGroup (spinRelSet cs cSign)

/-- The generator $s_i \in W'$ corresponding to `cs.simple i`. -/
def spinGen (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    SpinExtension cs cSign :=
  PresentedGroup.of (some i)

theorem spinGen_def (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    spinGen cs cSign i = PresentedGroup.of (some i) := by
  rfl

/-- The distinguished central involution $q \in W'$. -/
def spinQ (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    SpinExtension cs cSign :=
  PresentedGroup.of none

theorem spinQ_def (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinQ cs cSign = PresentedGroup.of none := by
  rfl

@[simp]
theorem spinGen_sq (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    (spinGen cs cSign i) ^ 2 = 1 := by
  have hmem : (FreeGroup.of (some i)) ^ 2 ∈ spinRelSet cs cSign := Or.inl ⟨i, rfl⟩
  simpa [spinGen, PresentedGroup.of] using PresentedGroup.one_of_mem hmem

@[simp]
theorem spinGen_mul_self (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    spinGen cs cSign i * spinGen cs cSign i = 1 := by
  simpa [pow_two] using spinGen_sq cs cSign i

@[simp]
theorem spinGen_inv (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    (spinGen cs cSign i)⁻¹ = spinGen cs cSign i :=
  inv_eq_of_mul_eq_one_left (spinGen_mul_self cs cSign i)

@[simp]
theorem spinQ_sq (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    (spinQ cs cSign) ^ 2 = 1 := by
  have hmem : (FreeGroup.of (none : Option B)) ^ 2 ∈ spinRelSet cs cSign := Or.inr (Or.inl rfl)
  simpa [spinQ, PresentedGroup.of] using PresentedGroup.one_of_mem hmem

@[simp]
theorem spinQ_mul_self (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinQ cs cSign * spinQ cs cSign = 1 := by
  simpa [pow_two] using spinQ_sq cs cSign

@[simp]
theorem spinQ_inv (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    (spinQ cs cSign)⁻¹ = spinQ cs cSign :=
  inv_eq_of_mul_eq_one_left (spinQ_mul_self cs cSign)

theorem spinQ_comm_spinGen (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    spinQ cs cSign * spinGen cs cSign i = spinGen cs cSign i * spinQ cs cSign := by
  have hmem :
      FreeGroup.of none * FreeGroup.of (some i) *
        (FreeGroup.of (some i) * FreeGroup.of none)⁻¹ ∈ spinRelSet cs cSign :=
    Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
  simpa [spinQ, spinGen, PresentedGroup.of] using PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem

/-- The generator `spinQ cs cSign` commutes with every element of `SpinExtension cs cSign`. -/
theorem spinQ_comm (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (x : SpinExtension cs cSign) :
    spinQ cs cSign * x = x * spinQ cs cSign := by
  let H : Subgroup (SpinExtension cs cSign) := Subgroup.centralizer {spinQ cs cSign}
  have hx : x ∈ H := by
    refine PresentedGroup.generated_by (spinRelSet cs cSign) H ?_ x
    rintro (_ | i)
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      rfl
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact spinQ_comm_spinGen cs cSign i
  exact hx (spinQ cs cSign) (Set.mem_singleton _)

theorem spinQ_mem_center (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinQ cs cSign ∈ Subgroup.center (SpinExtension cs cSign) :=
  Subgroup.mem_center_iff.mpr fun x ↦ (spinQ_comm cs cSign x).symm

theorem spinGen_mul_pow_eq (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    {i j : B} (hij : i ≠ j) (hM : M i j ≠ 0) :
    (spinGen cs cSign i * spinGen cs cSign j) ^ (M i j) =
      if cSign ⟨(cs.simple i, cs.simple j),
          (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
      then 1 else spinQ cs cSign := by
  have hmem :
      (FreeGroup.of (some i) * FreeGroup.of (some j)) ^ (M i j) *
        (if cSign ⟨(cs.simple i, cs.simple j),
          (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
        then (1 : FreeGroup (Option B))
        else FreeGroup.of none)⁻¹ ∈ spinRelSet cs cSign :=
    Or.inr (Or.inr (Or.inr ⟨i, j, hij, hM, rfl⟩))
  have hmk := PresentedGroup.mk_eq_mk_of_mul_inv_mem hmem
  split_ifs at hmk ⊢ <;> simpa [spinGen, spinQ, PresentedGroup.of] using hmk

theorem spinGen_mul_pow_eq_one_of_eq_one (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    {i j : B} (hij : i ≠ j) (hM : M i j ≠ 0)
    (hc : cSign ⟨(cs.simple i, cs.simple j),
      (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1) :
    (spinGen cs cSign i * spinGen cs cSign j) ^ (M i j) = 1 := by
  rw [spinGen_mul_pow_eq cs cSign hij hM]
  simp [hc]

theorem spinGen_mul_pow_eq_spinQ_of_eq_neg_one (cs : CoxeterSystem M W)
    (cSign : braidPairs cs → ℤˣ) {i j : B} (hij : i ≠ j) (hM : M i j ≠ 0)
    (hc : cSign ⟨(cs.simple i, cs.simple j),
      (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = -1) :
    (spinGen cs cSign i * spinGen cs cSign j) ^ (M i j) = spinQ cs cSign := by
  have hne : cSign ⟨(cs.simple i, cs.simple j),
      (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ ≠ 1 := by
    rw [hc]
    decide
  rw [spinGen_mul_pow_eq cs cSign hij hM]
  simp [hne]

/-- The canonical projection $\pi : W' \to W$ sending each generator $s_i$ to `cs.simple i` and
the central involution $q$ to `1` (Conjecture 6.2, Equation (20)). -/
def spinProj (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    SpinExtension cs cSign →* W :=
  PresentedGroup.toGroup (f := Option.elim' (1 : W) cs.simple) <| by
    rintro r (⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | ⟨i, j, hij, hM, rfl⟩)
    · simp [cs.simple_sq]
    · simp
    · simp
    · split_ifs <;> simp [cs.simple_mul_simple_pow]

@[simp]
theorem spinProj_spinGen (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (i : B) :
    spinProj cs cSign (spinGen cs cSign i) = cs.simple i := by
  simp [spinProj, spinGen]

@[simp]
theorem spinProj_spinQ (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinProj cs cSign (spinQ cs cSign) = 1 := by
  simp [spinProj, spinQ]

/-- The projection $\pi : W' \to W$ is unconditionally surjective (exactness at $W$ in
Equation (20)). -/
theorem spinProj_surjective (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    Function.Surjective (spinProj cs cSign) := by
  intro w
  induction w using cs.simple_induction with
  | simple i => exact ⟨spinGen cs cSign i, spinProj_spinGen cs cSign i⟩
  | one => exact ⟨1, map_one _⟩
  | mul w₁ w₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ * x₂, map_mul _ _ _⟩

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨a, ha⟩
  interval_cases a
  · left; rfl
  · right; rfl

/-- The canonical homomorphism $\iota : \mathbb{Z}/2\mathbb{Z} \to W'$ sending the generator of
$\mathbb{Z}/2\mathbb{Z}$ to the central involution `spinQ cs cSign` (Equation (20)). -/
def spinIncl (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    Multiplicative (ZMod 2) →* SpinExtension cs cSign where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else spinQ cs cSign
  map_one' := by simp
  map_mul' x y := by
    change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then 1 else spinQ cs cSign) =
      (if Multiplicative.toAdd x = 0 then 1 else spinQ cs cSign) *
        (if Multiplicative.toAdd y = 0 then 1 else spinQ cs cSign)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy <;>
      simp [hx, hy, h10, h11, spinQ_mul_self]

theorem spinIncl_ofAdd_zero (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinIncl cs cSign (Multiplicative.ofAdd 0) = 1 := by
  simp [spinIncl]

@[simp]
theorem spinIncl_ofAdd_one (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinIncl cs cSign (Multiplicative.ofAdd 1) = spinQ cs cSign := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [spinIncl, h10]

theorem mem_range_spinIncl_iff (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (x : SpinExtension cs cSign) :
    x ∈ (spinIncl cs cSign).range ↔ x = 1 ∨ x = spinQ cs cSign := by
  constructor
  · rintro ⟨a, rfl⟩
    by_cases h : a = 1
    · left; simp [spinIncl, h]
    · right; simp [spinIncl, h]
  · rintro (rfl | rfl)
    · exact ⟨Multiplicative.ofAdd 0, spinIncl_ofAdd_zero cs cSign⟩
    · exact ⟨Multiplicative.ofAdd 1, spinIncl_ofAdd_one cs cSign⟩

theorem range_spinIncl_normal (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    ((spinIncl cs cSign).range).Normal := by
  constructor
  intro x hx g
  rw [mem_range_spinIncl_iff] at hx ⊢
  rcases hx with rfl | rfl
  · left; simp
  · right
    rw [← spinQ_comm cs cSign g, mul_inv_cancel_right]

/-- Exactness at $W'$ holds unconditionally (Equation (20)): the kernel of $\pi : W' \to W$
equals the image of $\iota : \mathbb{Z}/2\mathbb{Z} \to W'$. -/
theorem ker_spinProj_eq_range_spinIncl (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    (spinProj cs cSign).ker = (spinIncl cs cSign).range := by
  have : ((spinIncl cs cSign).range).Normal := range_spinIncl_normal cs cSign
  apply le_antisymm
  · let N := (spinIncl cs cSign).range
    let f : B → SpinExtension cs cSign ⧸ N :=
      fun i ↦ QuotientGroup.mk (spinGen cs cSign i)
    have hf : CoxeterMatrix.IsLiftable M f := by
      intro i j
      change (QuotientGroup.mk' N (spinGen cs cSign i) *
        QuotientGroup.mk' N (spinGen cs cSign j)) ^ M i j = 1
      rw [← map_mul, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [mem_range_spinIncl_iff]
      by_cases hij : i = j
      · subst hij
        left
        simp
      · by_cases hM : M i j = 0
        · left
          simp [hM]
        · rw [spinGen_mul_pow_eq cs cSign hij hM]
          split_ifs <;> simp
    let φ : W →* SpinExtension cs cSign ⧸ N := cs.lift ⟨f, hf⟩
    have hcomp : φ.comp (spinProj cs cSign) = QuotientGroup.mk' N := by
      apply PresentedGroup.ext
      rintro (_ | i)
      · simp only [MonoidHom.comp_apply]
        change φ (spinProj cs cSign (spinQ cs cSign)) = QuotientGroup.mk' N (spinQ cs cSign)
        rw [spinProj_spinQ, map_one, QuotientGroup.mk'_apply]
        symm
        rw [QuotientGroup.eq_one_iff, mem_range_spinIncl_iff]
        exact Or.inr rfl
      · simp only [MonoidHom.comp_apply]
        change φ (spinProj cs cSign (spinGen cs cSign i)) =
          QuotientGroup.mk' N (spinGen cs cSign i)
        rw [spinProj_spinGen]
        exact cs.lift_apply_simple hf i
    intro x hx
    have hx' : QuotientGroup.mk' N x = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
    exact (QuotientGroup.eq_one_iff x).mp hx'
  · intro x hx
    rw [MonoidHom.mem_ker]
    rcases (mem_range_spinIncl_iff cs cSign x).mp hx with rfl | rfl
    · exact map_one _
    · exact spinProj_spinQ cs cSign

theorem mem_ker_spinProj_iff (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (x : SpinExtension cs cSign) :
    x ∈ (spinProj cs cSign).ker ↔ x = 1 ∨ x = spinQ cs cSign := by
  rw [ker_spinProj_eq_range_spinIncl, mem_range_spinIncl_iff]

/-- Injectivity of $\iota : \mathbb{Z}/2\mathbb{Z} \to W'$ is equivalent to $q \ne 1$ in $W'$. -/
theorem spinIncl_injective_iff (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    Function.Injective (spinIncl cs cSign) ↔ spinQ cs cSign ≠ 1 := by
  constructor
  · intro hinj hq
    have h01 : (Multiplicative.ofAdd (0 : ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := by
      apply hinj
      rw [spinIncl_ofAdd_zero, spinIncl_ofAdd_one, hq]
    exact (by decide : (0 : ZMod 2) ≠ 1) (Multiplicative.ofAdd.injective h01)
  · intro hq x y hxy
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hxy' :
        (if Multiplicative.toAdd x = 0 then (1 : SpinExtension cs cSign) else spinQ cs cSign) =
          if Multiplicative.toAdd y = 0 then 1 else spinQ cs cSign := hxy
    have hto : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd x) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd y) with hy | hy
      · rw [hx, hy]
      · simp only [hx, hy, ↓reduceIte, h10] at hxy'
        exact False.elim (hq hxy'.symm)
      · simp only [hx, hy, ↓reduceIte, h10] at hxy'
        exact False.elim (hq hxy')
      · rw [hx, hy]
    exact Multiplicative.toAdd.injective hto

/-- The kernel $\mathrm{Ker}\,\pi$ has cardinality $2$ if and only if $q \ne 1$ in $W'$. -/
theorem natCard_ker_spinProj_eq_two_iff (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    Nat.card (spinProj cs cSign).ker = 2 ↔ spinQ cs cSign ≠ 1 := by
  constructor
  · intro hcard hq
    have hsub : Subsingleton (spinProj cs cSign).ker := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      have hx : x.1 = 1 := by
        rcases (mem_ker_spinProj_iff cs cSign x.1).mp x.2 with h | h
        · exact h
        · exact h.trans hq
      have hy : y.1 = 1 := by
        rcases (mem_ker_spinProj_iff cs cSign y.1).mp y.2 with h | h
        · exact h
        · exact h.trans hq
      exact hx.trans hy.symm
    have h1 : Nat.card (spinProj cs cSign).ker = 1 := Nat.card_unique
    omega
  · intro hq
    have hinj : Function.Injective (spinIncl cs cSign) :=
      (spinIncl_injective_iff cs cSign).mpr hq
    let e : Multiplicative (ZMod 2) ≃ (spinProj cs cSign).ker :=
      Equiv.ofBijective
        (fun a ↦ ⟨spinIncl cs cSign a, by
          rw [ker_spinProj_eq_range_spinIncl]
          exact ⟨a, rfl⟩⟩)
        ⟨fun a b hab ↦ hinj (congr_arg Subtype.val hab),
         fun ⟨x, hx⟩ ↦ by
           rw [ker_spinProj_eq_range_spinIncl] at hx
           obtain ⟨a, rfl⟩ := hx
           exact ⟨a, rfl⟩⟩
    rw [← Nat.card_congr e]
    change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

/-- Conjecture 6.2 (Equation (20)): for every sign assignment `cSign : braidPairs cs → ℤˣ`
invariant under simultaneous conjugation and coordinate swapping, the sequence
$1 \to \mathbb{Z}/2\mathbb{Z} \xrightarrow{\iota} W' \xrightarrow{\pi} W \to 1$ is exact. -/
def SpinExtensionExactConjecture (cs : CoxeterSystem M W) : Prop :=
  ∀ (cSign : braidPairs cs → ℤˣ),
    (∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p') →
    (∀ p : braidPairs cs,
      cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩) →
    Function.Injective (spinIncl cs cSign) ∧
      (spinIncl cs cSign).range = (spinProj cs cSign).ker ∧
      Function.Surjective (spinProj cs cSign)

theorem spinExtensionExactConjecture_def (cs : CoxeterSystem M W) :
    SpinExtensionExactConjecture cs =
      ∀ (cSign : braidPairs cs → ℤˣ),
        (∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p') →
        (∀ p : braidPairs cs,
          cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩) →
        Function.Injective (spinIncl cs cSign) ∧
          (spinIncl cs cSign).range = (spinProj cs cSign).ker ∧
          Function.Surjective (spinProj cs cSign) := by
  rfl

theorem spinExtensionExactConjecture_iff (cs : CoxeterSystem M W) :
    SpinExtensionExactConjecture cs ↔
      ∀ (cSign : braidPairs cs → ℤˣ),
        (∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p') →
        (∀ p : braidPairs cs,
          cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩) →
        Function.Injective (spinIncl cs cSign) ∧
          (spinIncl cs cSign).range = (spinProj cs cSign).ker ∧
          Function.Surjective (spinProj cs cSign) := by
  rfl

/-- Equivalent formulation of Conjecture 6.2 in terms of nontriviality of the central element
$q$. -/
theorem spinExtensionExactConjecture_iff_spinQ_ne_one (cs : CoxeterSystem M W) :
    SpinExtensionExactConjecture cs ↔
      ∀ (cSign : braidPairs cs → ℤˣ),
        (∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p') →
        (∀ p : braidPairs cs,
          cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩) →
        spinQ cs cSign ≠ 1 := by
  constructor
  · intro h cSign hc_conj hc_swap
    exact (spinIncl_injective_iff cs cSign).mp (h cSign hc_conj hc_swap).1
  · intro h cSign hc_conj hc_swap
    exact ⟨(spinIncl_injective_iff cs cSign).mpr (h cSign hc_conj hc_swap),
      (ker_spinProj_eq_range_spinIncl cs cSign).symm,
      spinProj_surjective cs cSign⟩

/-- Equivalent formulation of Conjecture 6.2 in terms of $|\mathrm{Ker}\,\pi| = 2$. -/
theorem spinExtensionExactConjecture_iff_natCard_ker_eq_two (cs : CoxeterSystem M W) :
    SpinExtensionExactConjecture cs ↔
      ∀ (cSign : braidPairs cs → ℤˣ),
        (∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p') →
        (∀ p : braidPairs cs,
          cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩) →
        Nat.card (spinProj cs cSign).ker = 2 := by
  rw [spinExtensionExactConjecture_iff_spinQ_ne_one]
  constructor
  · intro h cSign hc_conj hc_swap
    exact (natCard_ker_spinProj_eq_two_iff cs cSign).mpr (h cSign hc_conj hc_swap)
  · intro h cSign hc_conj hc_swap
    exact (natCard_ker_spinProj_eq_two_iff cs cSign).mp (h cSign hc_conj hc_swap)

end SpinExtensionGroup

section ConditionalParity

/-! ### Conditional parity implication from spin-extension exactness -/

/-- The lifted product $s_{i_1} s_{i_2} \cdots s_{i_k} \in W'$ of a word `a : List B`. -/
def spinWordProd (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (a : List B) :
    SpinExtension cs cSign :=
  (a.map (spinGen cs cSign)).prod

theorem spinWordProd_def (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) (a : List B) :
    spinWordProd cs cSign a = (a.map (spinGen cs cSign)).prod := by
  rfl

@[simp]
theorem spinWordProd_nil (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ) :
    spinWordProd cs cSign [] = 1 := by
  rfl

@[simp]
theorem spinWordProd_cons (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (i : B) (a : List B) :
    spinWordProd cs cSign (i :: a) = spinGen cs cSign i * spinWordProd cs cSign a := by
  rfl

@[simp]
theorem spinWordProd_append (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (a b : List B) :
    spinWordProd cs cSign (a ++ b) =
      spinWordProd cs cSign a * spinWordProd cs cSign b := by
  simp [spinWordProd]

@[simp]
theorem spinProj_spinWordProd (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (a : List B) :
    spinProj cs cSign (spinWordProd cs cSign a) = cs.wordProd a := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [spinWordProd_cons, map_mul, spinProj_spinGen, ih, wordProd_cons]

private lemma mul_mul_pow_eq_pow_mul {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    x * (y * x) ^ k = (x * y) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    simp only [mul_assoc]

private lemma spinWordProd_leftAlternatingWord_mul_inv (cs : CoxeterSystem M W)
    (cSign : braidPairs cs → ℤˣ) (i j : B) (k : ℕ) :
    spinWordProd cs cSign (leftAlternatingWord i j k) *
        (spinWordProd cs cSign (leftAlternatingWord j i k))⁻¹ =
      (spinGen cs cSign i * spinGen cs cSign j) ^ k := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih =>
    rw [leftAlternatingWord_succ, leftAlternatingWord_succ, spinWordProd_cons, spinWordProd_cons,
      mul_inv_rev, spinGen_inv cs cSign j]
    calc
      spinGen cs cSign i * spinWordProd cs cSign (leftAlternatingWord j i k) *
          ((spinWordProd cs cSign (leftAlternatingWord i j k))⁻¹ * spinGen cs cSign j)
        = spinGen cs cSign i *
            (spinWordProd cs cSign (leftAlternatingWord j i k) *
              (spinWordProd cs cSign (leftAlternatingWord i j k))⁻¹) *
            spinGen cs cSign j := by
          simp only [mul_assoc]
      _ = spinGen cs cSign i * (spinGen cs cSign j * spinGen cs cSign i) ^ k *
            spinGen cs cSign j := by
          rw [ih j i]
      _ = (spinGen cs cSign i * spinGen cs cSign j) ^ k * spinGen cs cSign i *
            spinGen cs cSign j := by
          rw [mul_mul_pow_eq_pow_mul]
      _ = (spinGen cs cSign i * spinGen cs cSign j) ^ (k + 1) := by
          rw [pow_succ, mul_assoc]

/-- Under a braid-word replacement `(i, j) ↦ (j, i)`, the lifted word product in $W'$ changes by
the factor `(spinGen cs cSign i * spinGen cs cSign j) ^ (M i j)`. -/
theorem spinWordProd_leftBraidWord (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    {i j : B} (hij : i ≠ j) (hM : M i j ≠ 0) :
    spinWordProd cs cSign (leftBraidWord M i j) =
      (if cSign ⟨(cs.simple i, cs.simple j),
          (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ = 1
        then 1 else spinQ cs cSign) *
      spinWordProd cs cSign (leftBraidWord M j i) := by
  have h1 :
      spinWordProd cs cSign (leftBraidWord M i j) *
          (spinWordProd cs cSign (leftBraidWord M j i))⁻¹ =
        (spinGen cs cSign i * spinGen cs cSign j) ^ (M i j) := by
    have h0 := spinWordProd_leftAlternatingWord_mul_inv cs cSign i j (M i j)
    simpa only [leftBraidWord_def, M.symmetric j i] using h0
  have h2 := eq_mul_of_mul_inv_eq h1
  rwa [spinGen_mul_pow_eq cs cSign hij hM] at h2

/-- Under an elementary `(s, t)`-braid move `a → b`, the lifted word product in $W'$ is multiplied
by `1` if `cSign p = 1` and by `spinQ cs cSign` if `cSign p = -1`. -/
theorem spinWordProd_of_isSimpleBraidMove (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    {p : braidPairs cs} {a b : List B} (hmove : IsSimpleBraidMove cs p.1.1 p.1.2 a b) :
    spinWordProd cs cSign b =
      (if cSign p = 1 then 1 else spinQ cs cSign) * spinWordProd cs cSign a := by
  obtain ⟨i, j, hi, hj, hbraid⟩ := (isSimpleBraidMove_iff cs p.1.1 p.1.2 a b).mp hmove
  obtain ⟨pre, suf, hij, hM, rfl, rfl⟩ := (isBraidMoveAt_iff M i j a b).mp hbraid
  have hp : (⟨(cs.simple i, cs.simple j),
      (simple_mem_braidPairs_iff cs).mpr ⟨hij, hM⟩⟩ : braidPairs cs) = p :=
    Subtype.ext (Prod.ext hi hj)
  have hmid := spinWordProd_leftBraidWord cs cSign hij hM
  rw [hp] at hmid
  set fac : SpinExtension cs cSign := if cSign p = 1 then 1 else spinQ cs cSign
  have hfac_comm : ∀ x : SpinExtension cs cSign, x * fac = fac * x := by
    intro x
    dsimp only [fac]
    split_ifs
    · simp
    · exact (spinQ_comm cs cSign x).symm
  have hfac_sq : fac * fac = 1 := by
    dsimp only [fac]
    split_ifs
    · simp
    · exact spinQ_mul_self cs cSign
  have hab :
      spinWordProd cs cSign (pre ++ leftBraidWord M i j ++ suf) =
        fac * spinWordProd cs cSign (pre ++ leftBraidWord M j i ++ suf) := by
    simp only [spinWordProd_append]
    rw [hmid, ← mul_assoc (spinWordProd cs cSign pre), hfac_comm]
    simp only [mul_assoc]
  rw [hab, ← mul_assoc, hfac_sq, one_mul]

/-- Given a set-theoretic section `sec : W → W'` of `spinProj cs cSign`, the lifted product of any
word `a` equals either `sec (cs.wordProd a)` or `spinQ cs cSign * sec (cs.wordProd a)`. -/
theorem spinWordProd_eq_sec_or_spinQ_mul_sec (cs : CoxeterSystem M W)
    (cSign : braidPairs cs → ℤˣ) (sec : W → SpinExtension cs cSign)
    (hsec : ∀ w : W, spinProj cs cSign (sec w) = w) (a : List B) :
    spinWordProd cs cSign a = sec (cs.wordProd a) ∨
      spinWordProd cs cSign a = spinQ cs cSign * sec (cs.wordProd a) := by
  have hker :
      spinWordProd cs cSign a * (sec (cs.wordProd a))⁻¹ ∈ (spinProj cs cSign).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, spinProj_spinWordProd, hsec, mul_inv_cancel]
  rcases (mem_ker_spinProj_iff cs cSign _).mp hker with h | h
  · left
    exact eq_of_mul_inv_eq_one h
  · right
    exact eq_mul_of_mul_inv_eq h

/-- The sign in `{1, -1}` of an expression `a : List B` relative to a section `sec : W → W'` of
$\pi : W' \to W$. -/
noncomputable def spinExpressionSign (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (sec : W → SpinExtension cs cSign) (a : List B) : ℤˣ := by
  classical
  exact if spinWordProd cs cSign a = sec (cs.wordProd a) then 1 else -1

theorem spinExpressionSign_def (cs : CoxeterSystem M W) (cSign : braidPairs cs → ℤˣ)
    (sec : W → SpinExtension cs cSign) (a : List B) :
    spinExpressionSign cs cSign sec a =
      @ite ℤˣ (spinWordProd cs cSign a = sec (cs.wordProd a))
        (Classical.propDecidable _) 1 (-1) := by
  rfl

/-- Under an elementary `(s, t)`-braid move `a → b` with `p = (s, t) ∈ braidPairs cs`, the
expression sign multiplies by `cSign p` whenever `sec` is a section of `spinProj cs cSign` and
`spinQ cs cSign ≠ 1`. -/
theorem spinExpressionSign_of_isSimpleBraidMove (cs : CoxeterSystem M W)
    (cSign : braidPairs cs → ℤˣ) (sec : W → SpinExtension cs cSign)
    (hsec : ∀ w : W, spinProj cs cSign (sec w) = w) (hq : spinQ cs cSign ≠ 1)
    {p : braidPairs cs} {a b : List B} (hmove : IsSimpleBraidMove cs p.1.1 p.1.2 a b) :
    spinExpressionSign cs cSign sec b = cSign p * spinExpressionSign cs cSign sec a := by
  have hw : cs.wordProd b = cs.wordProd a := hmove.wordProd_eq.symm
  have hprod := spinWordProd_of_isSimpleBraidMove cs cSign hmove
  have hdisj := spinWordProd_eq_sec_or_spinQ_mul_sec cs cSign sec hsec a
  have hne : spinQ cs cSign * sec (cs.wordProd a) ≠ sec (cs.wordProd a) := by
    intro heq
    exact hq (mul_eq_right.mp heq)
  rcases Int.units_eq_one_or (cSign p) with hc | hc
  · simp only [hc, ↓reduceIte, one_mul] at hprod
    rw [hc, one_mul, spinExpressionSign, spinExpressionSign, hprod, hw]
  · have hcne : cSign p ≠ 1 := by
      rw [hc]
      decide
    simp only [hcne, ↓reduceIte] at hprod
    rw [hc, spinExpressionSign, spinExpressionSign, hprod, hw]
    rcases hdisj with ha | ha
    · simp [ha, hne]
    · simp [ha, ← mul_assoc, spinQ_mul_self, hne]

private lemma prod_fin_div_eq {G : Type*} [CommGroup G] :
    ∀ {n : ℕ} (f : Fin (n + 1) → G),
      (∏ i : Fin n, f i.succ * (f i.castSucc)⁻¹) =
        f ⟨n, Nat.lt_succ_self n⟩ * (f ⟨0, Nat.zero_lt_succ n⟩)⁻¹
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc]
    have hih := prod_fin_div_eq (fun i : Fin (n + 1) ↦ f i.castSucc)
    change (∏ i : Fin n, f i.succ.castSucc * (f i.castSucc.castSucc)⁻¹) * _ = _
    rw [hih]
    have hlast : (Fin.last n).castSucc = ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ := rfl
    have hsucc : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    rw [hlast, hsucc]
    calc
      f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ * (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)⁻¹ *
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ *
            (f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)⁻¹)
        = (f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ *
            (f ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩)⁻¹) *
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ * (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)⁻¹) := by
          ac_rfl
      _ = f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ * (f ⟨0, Nat.zero_lt_succ (n + 1)⟩)⁻¹ := by
          rw [mul_inv_cancel, one_mul]

private lemma prod_ite_neg_one_eq_pow {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∏ i : α, if P i then (-1 : ℤˣ) else 1) =
      (-1 : ℤˣ) ^ (∑ i : α, if P i then (1 : ℕ) else 0) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

private lemma countColorPair_eq_sum (cs : CoxeterSystem M W) {w : W}
    [DecidableEq (BraidColor cs)] (C : ExpressionCycle cs w) (c : BraidColor cs) :
    C.countColorPair c =
      ∑ i : Fin C.length, if C.color i = c ∨ C.color i = braidColorOp cs c then 1 else 0 := by
  by_cases hcc : c = braidColorOp cs c
  · rw [C.countColorPair_eq_of_eq hcc, C.countColor_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [← hcc]
  · rw [C.countColorPair_eq_add_of_ne hcc, C.countColor_eq_sum, C.countColor_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : C.color i = c
    · simp [h1, hcc]
    · by_cases h2 : C.color i = braidColorOp cs c
      · simp [h2, Ne.symm hcc]
      · simp [h1, h2]

/-- Conditional parity implication (Section 6): if Conjecture 6.2 (`SpinExtensionExactConjecture`)
holds for `cs`, then Conjecture 6.1(b) (`ExpressionColorParity`) holds for `cs`. -/
theorem expressionColorParity_of_spinExtensionExactConjecture (cs : CoxeterSystem M W)
    (hconj : SpinExtensionExactConjecture cs) : ExpressionColorParity cs := by
  classical
  intro w C c
  let cSign : braidPairs cs → ℤˣ :=
    fun p ↦ if braidColorMk cs p = c ∨ braidColorMk cs p = braidColorOp cs c then -1 else 1
  have hc_conj : ∀ p p' : braidPairs cs, (braidPairSetoid cs).r p p' → cSign p = cSign p' := by
    intro p p' hr
    have hcol : braidColorMk cs p = braidColorMk cs p' :=
      (braidColorMk_eq_iff cs p p').mpr ((braidPairSetoid_r_iff cs p p').mp hr)
    dsimp only [cSign]
    rw [hcol]
  have hc_swap : ∀ p : braidPairs cs,
      cSign p = cSign ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩ := by
    intro p
    dsimp only [cSign]
    have hiff :
        (braidColorMk cs p = c ∨ braidColorMk cs p = braidColorOp cs c) ↔
          (braidColorMk cs ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩ = c ∨
            braidColorMk cs ⟨p.1.swap, (braidPairs_swap_iff cs).mpr p.2⟩ = braidColorOp cs c) := by
      rw [← braidColorOp_mk cs p, braidColorOp_eq_iff, (braidColorOp_injective cs).eq_iff,
        or_comm]
    simp only [hiff]
  have hq : spinQ cs cSign ≠ 1 :=
    ((spinExtensionExactConjecture_iff_spinQ_ne_one cs).mp hconj) cSign hc_conj hc_swap
  let sec : W → SpinExtension cs cSign := Function.surjInv (spinProj_surjective cs cSign)
  have hsec : ∀ x : W, spinProj cs cSign (sec x) = x :=
    Function.surjInv_eq (spinProj_surjective cs cSign)
  have hstep : ∀ i : Fin C.length,
      spinExpressionSign cs cSign sec (C.vertex i.succ).1 *
          (spinExpressionSign cs cSign sec (C.vertex i.castSucc).1)⁻¹ =
        if C.color i = c ∨ C.color i = braidColorOp cs c then (-1 : ℤˣ) else 1 := by
    intro i
    obtain ⟨p, hp_col, hmove⟩ := (expressionArc_iff cs _ _ _).mp (C.arc i)
    have hsign := spinExpressionSign_of_isSimpleBraidMove cs cSign sec hsec hq hmove
    rw [hsign, mul_inv_cancel_right]
    dsimp only [cSign]
    rw [hp_col]
  have hprod_one :
      (∏ i : Fin C.length,
        spinExpressionSign cs cSign sec (C.vertex i.succ).1 *
          (spinExpressionSign cs cSign sec (C.vertex i.castSucc).1)⁻¹) = 1 := by
    rw [prod_fin_div_eq (fun j : Fin (C.length + 1) ↦
      spinExpressionSign cs cSign sec (C.vertex j).1), C.closed, mul_inv_cancel]
  have hpow : (-1 : ℤˣ) ^ C.countColorPair c = 1 := by
    rw [countColorPair_eq_sum cs C c, ← prod_ite_neg_one_eq_pow]
    calc
      (∏ i : Fin C.length, if C.color i = c ∨ C.color i = braidColorOp cs c
          then (-1 : ℤˣ) else 1)
        = ∏ i : Fin C.length,
            spinExpressionSign cs cSign sec (C.vertex i.succ).1 *
              (spinExpressionSign cs cSign sec (C.vertex i.castSucc).1)⁻¹ :=
          Finset.prod_congr rfl fun i _ ↦ (hstep i).symm
      _ = 1 := hprod_one
  have hpow_int : (-1 : ℤ) ^ C.countColorPair c = 1 := by
    have hval := congr_arg Units.val hpow
    simpa using hval
  exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp hpow_int

/-- Conditional parity for reduced expressions: Conjecture 6.2 (`SpinExtensionExactConjecture`)
also yields color-pair parity for every directed cycle in the reduced-expression graph
$\mathcal{R}(w)$ (Theorem 2.3(b)). -/
theorem reducedWordCycle_even_countColorPair_of_spinExtensionExactConjecture
    (cs : CoxeterSystem M W) (hconj : SpinExtensionExactConjecture cs)
    (w : W) (C : ReducedWordCycle cs w) (c : BraidColor cs) :
    Even (C.countColorPair c) := by
  simpa using
    expressionColorParity_of_spinExtensionExactConjecture cs hconj w C.toExpressionCycle c

end ConditionalParity

end Papers.arxiv_1603_03138
