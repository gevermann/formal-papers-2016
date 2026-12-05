module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Tien-Son Pham, Nguyen Van
   Tuyen, "On the existence of Pareto solutions for polynomial vector optimization problems",
   arXiv:1611.07108, https://arxiv.org/abs/1611.07108, DOI:
   https://doi.org/10.1007/s10107-018-1271-7. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.RealAlgebraic.NashGerm
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Closure
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Semi-Algebraic Geometry Preliminaries and Polynomial Maps on Euclidean Space

Formalizes the preliminary Euclidean order, semi-algebraic geometry, and polynomial calculus
infrastructure under standard Lean axioms for Do Sang Kim, Tien-Son Pham, and Nguyen Van Tuyen,
*On the existence of Pareto solutions for polynomial vector optimization problems*
(`arXiv:1611.07108`).

## Main declarations

- `Papers.arxiv_1611_07108.nonnegOrthant`, `Papers.arxiv_1611_07108.interior_nonnegOrthant`,
  `Papers.arxiv_1611_07108.euclidLE`, `Papers.arxiv_1611_07108.euclidLETop`: nonnegative
  orthant $\mathbb{R}^m_+$, its interior, coordinatewise partial order, and extended sublevels.
- `Papers.arxiv_1611_07108.IsEuclidSemialgebraic`,
  `Papers.arxiv_1611_07108.IsEuclidSemialgebraicMap`,
  `Papers.arxiv_1611_07108.isEuclidSemialgebraic_iff_exists_finite_union`: semi-algebraic sets
  and maps on Euclidean spaces and basic polynomial sign characterization.
- `Papers.arxiv_1611_07108.polyEvalMap`, `Papers.arxiv_1611_07108.IsPolynomialMap`,
  `Papers.arxiv_1611_07108.gradient_mvPolynomial_eval`,
  `Papers.arxiv_1611_07108.fderiv_apply_eq_inner_gradient`,
  `Papers.arxiv_1611_07108.gradient_norm_sq`: polynomial maps and Euclidean gradients.
- `Papers.arxiv_1611_07108.IsEuclidSemialgebraicOn.isEuclidSemialgebraic_image`,
  `Papers.arxiv_1611_07108.isEuclidSemialgebraic_setOf_exists`,
  `Papers.arxiv_1611_07108.isEuclidSemialgebraic_setOf_forall`: Tarski–Seidenberg theorem and
  quantifier elimination.
- `Papers.arxiv_1611_07108.euclidSemialgebraicDim` and dimension laws under images, closures,
  boundaries, unions, and nonzero polynomial zero loci.
- `Papers.arxiv_1611_07108.curve_selection_at_infinity`,
  `Papers.arxiv_1611_07108.growth_dichotomy_lemma`,
  `Papers.arxiv_1611_07108.tendsto_mul_deriv_div_rpow`,
  `Papers.arxiv_1611_07108.monotonicity_lemma`: Curve Selection, Growth Dichotomy, and
  Monotonicity Lemmas.

## Source correspondence

Corresponds to `MAPR-D-17-00181_R2.tex`:
- Section 2 (`\label{Section2}`, lines 145–165), Theorem 2.1,
  Remark 2.1, Proposition 2.1, Lemma 2.1, Lemma 2.2, Lemma 2.3, and Section 3.2
  polynomial/gradient conventions (lines 287–299).
-/

@[expose] public section

namespace Papers.arxiv_1611_07108

open Asymptotics Filter Function MvPolynomial Set Topology

private noncomputable def coordCLM (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toContinuousLinearMap

private def toLpHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)).symm

/-! ### 1. Euclidean Orthant, Coordinatewise Order, and Extended Sublevel Bounds -/

section OrthantOrder
variable {m : ℕ} {x y z t : EuclideanSpace ℝ (Fin m)}

/-- The nonnegative orthant $\mathbb{R}^m_+ = \{t \in \mathbb{R}^m \mid \forall i, t_i \ge 0\}$,
realized as the carrier of `ProperCone.nonnegOrthant (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  (ProperCone.nonnegOrthant (Fin m) : Set (EuclideanSpace ℝ (Fin m)))
theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {t : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ t i} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff : t ∈ nonnegOrthant m ↔ ∀ i, 0 ≤ t i := Iff.rfl
/-- The zero vector belongs to $\mathbb{R}^m_+$. -/
theorem zero_mem_nonnegOrthant (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ nonnegOrthant m :=
  (ProperCone.nonnegOrthant (Fin m)).zero_mem
/-- The nonnegative orthant $\mathbb{R}^m_+$ is closed under vector addition. -/
theorem add_mem_nonnegOrthant (hx : x ∈ nonnegOrthant m) (hy : y ∈ nonnegOrthant m) :
    x + y ∈ nonnegOrthant m := (ProperCone.nonnegOrthant (Fin m)).add_mem hx hy
/-- The nonnegative orthant $\mathbb{R}^m_+$ is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonnegOrthant {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant m) :
    c • x ∈ nonnegOrthant m := fun i ↦ mul_nonneg hc (hx i)
/-- The nonnegative orthant $\mathbb{R}^m_+$ is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) :=
  (ProperCone.nonnegOrthant (Fin m)).isClosed
/-- The nonnegative orthant $\mathbb{R}^m_+$ is a convex cone in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) :=
  (ProperCone.nonnegOrthant (Fin m)).convex

/-- The interior of $\mathbb{R}^m_+$ consists of vectors with strictly positive coordinates. -/
theorem interior_nonnegOrthant (m : ℕ) :
    interior (nonnegOrthant m) = {t : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < t i} := by
  ext t
  exact ProperCone.mem_interior_nonnegOrthant_iff

/-- Coordinatewise partial order $x \le y$ on `EuclideanSpace ℝ (Fin m)`. -/
def euclidLE (x y : EuclideanSpace ℝ (Fin m)) : Prop := ∀ i, x i ≤ y i
theorem euclidLE_def (x y : EuclideanSpace ℝ (Fin m)) : euclidLE x y = (∀ i, x i ≤ y i) := rfl
@[simp, grind =] theorem euclidLE_iff : euclidLE x y ↔ ∀ i, x i ≤ y i := Iff.rfl
/-- Coordinatewise dominance $x \le y$ is equivalent to $y - x \in \mathbb{R}^m_+$. -/
theorem euclidLE_iff_sub_mem_nonnegOrthant : euclidLE x y ↔ y - x ∈ nonnegOrthant m :=
  forall_congr' fun _ ↦ sub_nonneg.symm
/-- Reflexivity of `euclidLE`. -/
theorem euclidLE_refl (x : EuclideanSpace ℝ (Fin m)) : euclidLE x x := fun _ ↦ le_rfl
/-- Transitivity of `euclidLE`. -/
theorem euclidLE_trans (hxy : euclidLE x y) (hyz : euclidLE y z) : euclidLE x z :=
  fun i ↦ (hxy i).trans (hyz i)
/-- Antisymmetry of `euclidLE`. -/
theorem euclidLE_antisymm (hxy : euclidLE x y) (hyx : euclidLE y x) : x = y := by
  ext i; exact le_antisymm (hxy i) (hyx i)

/-- Embedding $t \in \mathbb{R}^m$ into $(\mathbb{R} \cup \{+\infty\})^m$ (`Fin m → WithTop ℝ`). -/
def toWithTopVec (t : EuclideanSpace ℝ (Fin m)) : Fin m → WithTop ℝ := fun i ↦ (t i : WithTop ℝ)
@[simp, grind =] theorem toWithTopVec_apply (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    toWithTopVec t i = (t i : WithTop ℝ) := rfl
/-- Extended coordinatewise upper bound $x \le \bar{t}$ in $(\mathbb{R} \cup \{+\infty\})^m$. -/
def euclidLETop (x : EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) : Prop :=
  ∀ i, (x i : WithTop ℝ) ≤ tbar i
theorem euclidLETop_def (x : EuclideanSpace ℝ (Fin m)) (tbar : Fin m → WithTop ℝ) :
    euclidLETop x tbar = (∀ i, (x i : WithTop ℝ) ≤ tbar i) := rfl
@[simp, grind =] theorem euclidLETop_iff {tbar : Fin m → WithTop ℝ} :
    euclidLETop x tbar ↔ ∀ i, (x i : WithTop ℝ) ≤ tbar i := Iff.rfl
/-- Every vector satisfies the trivial extended upper bound $\bar{t} = (+\infty, \ldots, +\infty)$.
-/
theorem euclidLETop_top (x : EuclideanSpace ℝ (Fin m)) : euclidLETop x ⊤ := fun _ ↦ le_top
/-- Compatibility of `euclidLETop` on finite bounds `toWithTopVec t` with `euclidLE`. -/
theorem euclidLETop_toWithTopVec_iff : euclidLETop x (toWithTopVec t) ↔ euclidLE x t :=
  forall_congr' fun _ ↦ WithTop.coe_le_coe

/-- Every extended sublevel set $\{x \in \mathbb{R}^m \mid x \le \bar{t}\}$ is closed. -/
theorem isClosed_setOf_euclidLETop (tbar : Fin m → WithTop ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | euclidLETop x tbar} := by
  rw [show {x : EuclideanSpace ℝ (Fin m) | euclidLETop x tbar} =
      ⋂ i : Fin m, {x | (x i : WithTop ℝ) ≤ tbar i} by ext; simp]
  refine isClosed_iInter fun i ↦ ?_
  cases tbar i with
  | top => simp
  | coe r =>
    rw [show {x : EuclideanSpace ℝ (Fin m) | (x i : WithTop ℝ) ≤ (r : WithTop ℝ)} =
        {x | x i ≤ r} by ext; simp]
    exact isClosed_le (coordCLM m i).continuous continuous_const
/-- Every finite sublevel set $\{x \in \mathbb{R}^m \mid x \le t\}$ is closed. -/
theorem isClosed_setOf_euclidLE (t : EuclideanSpace ℝ (Fin m)) :
    IsClosed {x : EuclideanSpace ℝ (Fin m) | euclidLE x t} := by
  simpa using isClosed_setOf_euclidLETop (toWithTopVec t)
/-- Extended sublevel bounds pass to limits of convergent sequences in $\mathbb{R}^m$. -/
theorem euclidLETop_of_tendsto {seq : ℕ → EuclideanSpace ℝ (Fin m)} {tbar : Fin m → WithTop ℝ}
    (htend : Tendsto seq atTop (𝓝 t)) (hle : ∀ᶠ k in atTop, euclidLETop (seq k) tbar) :
    euclidLETop t tbar := (isClosed_setOf_euclidLETop tbar).mem_of_tendsto htend hle

end OrthantOrder

/-! ### 2. Euclidean Semi-Algebraic Sets and Maps -/

section Semialgebraic
variable {n m k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
  {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- A subset $A \subseteq \mathbb{R}^n$ is *semi-algebraic* if `WithLp.toLp 2 ⁻¹' A` is
semi-algebraic in `Fin n → ℝ`. -/
def IsEuclidSemialgebraic (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)
theorem isEuclidSemialgebraic_def (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsEuclidSemialgebraic A = TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A) := rfl
@[simp, grind =] theorem isEuclidSemialgebraic_iff :
    IsEuclidSemialgebraic A ↔ TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A) := Iff.rfl

/-- **Equivalence with finite unions of basic polynomial sign sets**: $A \subseteq \mathbb{R}^n$ is
semi-algebraic iff it is a finite union of basic polynomial equality/positivity sets. -/
theorem isEuclidSemialgebraic_iff_exists_finite_union :
    IsEuclidSemialgebraic A ↔
      ∃ (s : ℕ) (k l : Fin s → ℕ)
        (g : ∀ r : Fin s, Fin (k r) → MvPolynomial (Fin n) ℝ)
        (h : ∀ r : Fin s, Fin (l r) → MvPolynomial (Fin n) ℝ),
        A = ⋃ r : Fin s, {x : EuclideanSpace ℝ (Fin n) |
          (∀ i, MvPolynomial.eval x.ofLp (g r i) = 0) ∧
          (∀ j, 0 < MvPolynomial.eval x.ofLp (h r j))} := by
  classical
  constructor
  · intro hA
    obtain ⟨m, p, Φ, hsign⟩ := hA.exists_eq_setOf_sign_eval
    let S : Finset (Fin m → SignType) := Finset.univ.filter Φ
    let eS : Fin S.card ≃ {ε : Fin m → SignType // ε ∈ S} := S.equivFin.symm
    let Z (r : Fin S.card) := {i : Fin m // (eS r).1 i = 0}
    let P (r : Fin S.card) := {i : Fin m // (eS r).1 i = 1} ⊕ {i : Fin m // (eS r).1 i = -1}
    let eZ (r : Fin S.card) : Fin (Fintype.card (Z r)) ≃ Z r := (Fintype.equivFin (Z r)).symm
    let eP (r : Fin S.card) : Fin (Fintype.card (P r)) ≃ P r := (Fintype.equivFin (P r)).symm
    refine ⟨S.card, fun r ↦ Fintype.card (Z r), fun r ↦ Fintype.card (P r),
      fun r i ↦ p (eZ r i).1,
      fun r j ↦ match eP r j with | Sum.inl i => p i.1 | Sum.inr i => -p i.1, ?_⟩
    ext x; change x.ofLp ∈ WithLp.toLp 2 ⁻¹' A ↔ _
    rw [hsign]; simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hΦ
      have hmemS : (fun i ↦ SignType.sign (eval x.ofLp (p i))) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΦ⟩
      let r := eS.symm ⟨_, hmemS⟩
      have hr : (eS r).1 = fun i ↦ SignType.sign (eval x.ofLp (p i)) :=
        congrArg Subtype.val (eS.apply_symm_apply ⟨_, hmemS⟩)
      refine ⟨r, fun i ↦ sign_eq_zero_iff.mp ((congrFun hr (eZ r i).1).symm.trans (eZ r i).2),
        fun j ↦ ?_⟩
      cases hPj : eP r j with
      | inl i => exact sign_eq_one_iff.mp ((congrFun hr i.1).symm.trans i.2)
      | inr i =>
        dsimp only; rw [map_neg, neg_pos]
        exact sign_eq_neg_one_iff.mp ((congrFun hr i.1).symm.trans i.2)
    · rintro ⟨r, hg, hh⟩
      have heq : (fun i ↦ SignType.sign (eval x.ofLp (p i))) = (eS r).1 := funext fun i ↦ by
        cases hε : (eS r).1 i with
        | zero =>
          have h0 := hg ((eZ r).symm ⟨i, hε⟩); simp only [Equiv.apply_symm_apply] at h0; simp [h0]
        | pos =>
          have h1 := hh ((eP r).symm (Sum.inl ⟨i, hε⟩))
          simp only [Equiv.apply_symm_apply] at h1; exact sign_eq_one_iff.mpr h1
        | neg =>
          have h2 := hh ((eP r).symm (Sum.inr ⟨i, hε⟩))
          simp only [Equiv.apply_symm_apply, map_neg, neg_pos] at h2
          exact sign_eq_neg_one_iff.mpr h2
      rw [heq]; exact (Finset.mem_filter.mp (eS r).2).2
  · rintro ⟨s, k, l, g, h, rfl⟩
    rw [isEuclidSemialgebraic_iff, preimage_iUnion]
    refine TauCeti.IsSemialgebraic.iUnion fun r ↦ ?_
    convert (TauCeti.IsSemialgebraic.iInter fun i : Fin (k r) ↦
        TauCeti.isSemialgebraic_eval_eq_zero (g r i)).inter
      (TauCeti.IsSemialgebraic.iInter fun j : Fin (l r) ↦
        TauCeti.isSemialgebraic_eval_pos (h r j)) using 1
    ext u; simp

/-- A subset $C \subseteq \mathbb{R}^n \times \mathbb{R}^m$ is *semi-algebraic* if its concatenated
image in $\mathbb{R}^{n + m}$ is semi-algebraic. -/
def IsEuclidProdSemialgebraic (C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Prop := IsEuclidSemialgebraic {z : EuclideanSpace ℝ (Fin (n + m)) |
      (WithLp.toLp 2 (z.ofLp ∘ Fin.castAdd m), WithLp.toLp 2 (z.ofLp ∘ Fin.natAdd n)) ∈ C}

theorem isEuclidProdSemialgebraic_iff_sum
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    IsEuclidProdSemialgebraic C ↔ TauCeti.IsSemialgebraic {w : Fin n ⊕ Fin m → ℝ |
      (WithLp.toLp 2 (w ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inr)) ∈ C} := by
  rw [IsEuclidProdSemialgebraic, isEuclidSemialgebraic_iff,
    ← TauCeti.isSemialgebraic_preimage_comp_equiv
      (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).symm]
  convert Iff.rfl using 2; ext w; simp only [mem_preimage, mem_ofPred_eq]
  have h1 : w ∘ Sum.inl = (w ∘ finSumFinEquiv.symm) ∘ Fin.castAdd m := by ext i; simp
  have h2 : w ∘ Sum.inr = (w ∘ finSumFinEquiv.symm) ∘ Fin.natAdd n := by ext j; simp
  exact iff_of_eq (by congr 2 <;> [exact congrArg _ h1; exact congrArg _ h2])

/-- A map $F \colon \mathbb{R}^n \to \mathbb{R}^m$ is *semi-algebraic on $A \subseteq \mathbb{R}^n$*
if $A$ and its graph over $A$ in $\mathbb{R}^n \times \mathbb{R}^m$ are semi-algebraic. -/
def IsEuclidSemialgebraicOn (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEuclidSemialgebraic A ∧ IsEuclidProdSemialgebraic {p | p.1 ∈ A ∧ p.2 = F p.1}
theorem isEuclidSemialgebraicOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (A : Set (EuclideanSpace ℝ (Fin n))) : IsEuclidSemialgebraicOn F A =
    (IsEuclidSemialgebraic A ∧ IsEuclidProdSemialgebraic {p | p.1 ∈ A ∧ p.2 = F p.1}) := rfl
@[simp, grind =] theorem isEuclidSemialgebraicOn_iff_tauCeti :
    IsEuclidSemialgebraicOn F A ↔
      TauCeti.IsSemialgebraicOn (fun u ↦ (F (WithLp.toLp 2 u)).ofLp) (WithLp.toLp 2 ⁻¹' A) := by
  rw [IsEuclidSemialgebraicOn, isEuclidProdSemialgebraic_iff_sum, TauCeti.isSemialgebraicOn_def,
    isEuclidSemialgebraic_iff]
  refine and_congr_right fun _ ↦ ?_; convert Iff.rfl using 2; ext w
  rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]; simp only [mem_preimage, mem_ofPred_eq]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [← h], fun h ↦ by rw [← h]⟩

/-- Graph characterization with codomain $T \subseteq \mathbb{R}^m$ when $F(A) \subseteq T$. -/
theorem isEuclidSemialgebraicOn_iff_graph_prod {T : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsEuclidSemialgebraic A) (hmaps : MapsTo F A T) :
    IsEuclidSemialgebraicOn F A ↔ IsEuclidProdSemialgebraic {p | p ∈ A ×ˢ T ∧ p.2 = F p.1} := by
  rw [IsEuclidSemialgebraicOn]
  have heq : {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | p.1 ∈ A ∧ p.2 = F p.1} =
      {p | p ∈ A ×ˢ T ∧ p.2 = F p.1} := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_prod]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨⟨hx, hy.symm ▸ hmaps hx⟩, hy⟩, fun ⟨⟨hx, _⟩, hy⟩ ↦ ⟨hx, hy⟩⟩
  rw [heq]; exact ⟨And.right, fun hg ↦ ⟨hA, hg⟩⟩
/-- A map $F \colon \mathbb{R}^n \to \mathbb{R}^m$ is *semi-algebraic* if so on `univ`. -/
def IsEuclidSemialgebraicMap (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsEuclidSemialgebraicOn F univ
theorem isEuclidSemialgebraicMap_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsEuclidSemialgebraicMap F = IsEuclidSemialgebraicOn F univ := rfl
@[simp, grind =] theorem isEuclidSemialgebraicMap_iff_tauCeti : IsEuclidSemialgebraicMap F ↔
    TauCeti.IsSemialgebraicMap (fun u ↦ (F (WithLp.toLp 2 u)).ofLp) := by
  simp [IsEuclidSemialgebraicMap]

/-- The empty set in $\mathbb{R}^n$ is semi-algebraic. -/
theorem isEuclidSemialgebraic_empty :
    IsEuclidSemialgebraic (∅ : Set (EuclideanSpace ℝ (Fin n))) := TauCeti.isSemialgebraic_empty
/-- The ambient space $\mathbb{R}^n$ is semi-algebraic. -/
theorem isEuclidSemialgebraic_univ :
    IsEuclidSemialgebraic (univ : Set (EuclideanSpace ℝ (Fin n))) := TauCeti.isSemialgebraic_univ
/-- Complements of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.compl (hA : IsEuclidSemialgebraic A) : IsEuclidSemialgebraic Aᶜ :=
  TauCeti.IsSemialgebraic.compl hA
/-- Complement invariance of `IsEuclidSemialgebraic`. -/
theorem isEuclidSemialgebraic_compl_iff :
    IsEuclidSemialgebraic Aᶜ ↔ IsEuclidSemialgebraic A := by
  rw [isEuclidSemialgebraic_iff, isEuclidSemialgebraic_iff, preimage_compl]
  exact TauCeti.isSemialgebraic_compl_iff
/-- Binary unions of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.union (hA : IsEuclidSemialgebraic A) (hB : IsEuclidSemialgebraic B) :
    IsEuclidSemialgebraic (A ∪ B) := TauCeti.IsSemialgebraic.union hA hB
/-- Binary intersections of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.inter (hA : IsEuclidSemialgebraic A) (hB : IsEuclidSemialgebraic B) :
    IsEuclidSemialgebraic (A ∩ B) := TauCeti.IsSemialgebraic.inter hA hB
/-- Set differences of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.sdiff (hA : IsEuclidSemialgebraic A) (hB : IsEuclidSemialgebraic B) :
    IsEuclidSemialgebraic (A \ B) := TauCeti.IsSemialgebraic.sdiff hA hB
/-- Finite indexed unions of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.iUnion {ι : Type*} [Finite ι]
    {S : ι → Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ i, IsEuclidSemialgebraic (S i)) :
    IsEuclidSemialgebraic (⋃ i, S i) := by
  rw [isEuclidSemialgebraic_iff, preimage_iUnion]; exact TauCeti.IsSemialgebraic.iUnion hS
/-- Finite indexed intersections of semi-algebraic subsets of $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.iInter {ι : Type*} [Finite ι]
    {S : ι → Set (EuclideanSpace ℝ (Fin n))} (hS : ∀ i, IsEuclidSemialgebraic (S i)) :
    IsEuclidSemialgebraic (⋂ i, S i) := by
  rw [isEuclidSemialgebraic_iff, preimage_iInter]; exact TauCeti.IsSemialgebraic.iInter hS
/-- Cartesian products of semi-algebraic sets are semi-algebraic. -/
theorem IsEuclidSemialgebraic.prod {T : Set (EuclideanSpace ℝ (Fin m))}
    (hA : IsEuclidSemialgebraic A) (hT : IsEuclidSemialgebraic T) :
    IsEuclidProdSemialgebraic (A ×ˢ T) := by
  rw [isEuclidProdSemialgebraic_iff_sum]; exact hA.preimage_sumArrowEquivProdArrow_prod hT
/-- The nonnegative orthant $\mathbb{R}^m_+$ is semi-algebraic. -/
theorem isEuclidSemialgebraic_nonnegOrthant (m : ℕ) : IsEuclidSemialgebraic (nonnegOrthant m) := by
  rw [isEuclidSemialgebraic_iff]
  convert TauCeti.IsSemialgebraic.iInter
    (fun i : Fin m ↦ TauCeti.isSemialgebraic_eval_nonneg (X i : MvPolynomial (Fin m) ℝ)) using 1
  ext u; simp
/-- Every extended sublevel set $\{x \in \mathbb{R}^m \mid x \le \bar{t}\}$ is semi-algebraic. -/
theorem isEuclidSemialgebraic_setOf_euclidLETop (tbar : Fin m → WithTop ℝ) :
    IsEuclidSemialgebraic {x : EuclideanSpace ℝ (Fin m) | euclidLETop x tbar} := by
  rw [show {x : EuclideanSpace ℝ (Fin m) | euclidLETop x tbar} =
      ⋂ i : Fin m, {x | (x i : WithTop ℝ) ≤ tbar i} by ext; simp]
  refine IsEuclidSemialgebraic.iInter fun i ↦ ?_
  cases tbar i with
  | top => simp
  | coe r =>
    rw [isEuclidSemialgebraic_iff]
    convert TauCeti.isSemialgebraic_eval_le (X i : MvPolynomial (Fin m) ℝ) (C r) using 1
    ext u; simp
/-- Open Euclidean balls are semi-algebraic. -/
theorem isEuclidSemialgebraic_ball (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsEuclidSemialgebraic (Metric.ball x r) := TauCeti.isSemialgebraic_preimage_toLp_ball x r
/-- Closed Euclidean balls are semi-algebraic. -/
theorem isEuclidSemialgebraic_closedBall (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsEuclidSemialgebraic (Metric.closedBall x r) :=
  TauCeti.isSemialgebraic_preimage_toLp_closedBall x r
/-- Euclidean spheres are semi-algebraic. -/
theorem isEuclidSemialgebraic_sphere (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    IsEuclidSemialgebraic (Metric.sphere x r) := by
  rw [← Metric.closedBall_sdiff_ball]
  exact (isEuclidSemialgebraic_closedBall x r).sdiff (isEuclidSemialgebraic_ball x r)
/-- Topological closures of semi-algebraic sets in $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.closure (hA : IsEuclidSemialgebraic A) :
    IsEuclidSemialgebraic (_root_.closure A) := by
  change TauCeti.IsSemialgebraic ((toLpHomeomorph n) ⁻¹' _root_.closure A)
  rw [(toLpHomeomorph n).preimage_closure]; exact TauCeti.IsSemialgebraic.closure hA
/-- Topological interiors of semi-algebraic sets in $\mathbb{R}^n$ are semi-algebraic. -/
theorem IsEuclidSemialgebraic.interior (hA : IsEuclidSemialgebraic A) :
    IsEuclidSemialgebraic (_root_.interior A) := by
  change TauCeti.IsSemialgebraic ((toLpHomeomorph n) ⁻¹' _root_.interior A)
  rw [(toLpHomeomorph n).preimage_interior]; exact TauCeti.IsSemialgebraic.interior hA
/-- Every connected component of a semi-algebraic subset of $\mathbb{R}^n$ is semi-algebraic. -/
theorem IsEuclidSemialgebraic.connectedComponentIn (hA : IsEuclidSemialgebraic A)
    (x : EuclideanSpace ℝ (Fin n)) : IsEuclidSemialgebraic (_root_.connectedComponentIn A x) := by
  by_cases hx : x ∈ A
  · have himg := (toLpHomeomorph n).image_connectedComponentIn
      (s := (toLpHomeomorph n) ⁻¹' A) (x := x.ofLp) hx
    rw [(toLpHomeomorph n).image_preimage A] at himg
    have htx : toLpHomeomorph n x.ofLp = x := rfl; rw [htx] at himg
    have hpre : (toLpHomeomorph n) ⁻¹' _root_.connectedComponentIn A x =
        _root_.connectedComponentIn ((toLpHomeomorph n) ⁻¹' A) x.ofLp := by
      rw [← himg, (toLpHomeomorph n).preimage_image]
    change TauCeti.IsSemialgebraic ((toLpHomeomorph n) ⁻¹' _root_.connectedComponentIn A x)
    rw [hpre]; exact TauCeti.IsSemialgebraic.connectedComponentIn hA x.ofLp
  · rw [connectedComponentIn_eq_empty hx]; exact isEuclidSemialgebraic_empty
/-- A semi-algebraic subset of $\mathbb{R}^n$ has finitely many nonempty connected components. -/
theorem IsEuclidSemialgebraic.finite_image_connectedComponentIn (hA : IsEuclidSemialgebraic A) :
    (_root_.connectedComponentIn A '' A).Finite := by
  refine ((TauCeti.IsSemialgebraic.finite_image_connectedComponentIn hA).image
    (image (toLpHomeomorph n))).subset ?_
  rintro _ ⟨x, hxA, rfl⟩
  refine ⟨_root_.connectedComponentIn (WithLp.toLp 2 ⁻¹' A) x.ofLp, ⟨x.ofLp, hxA, rfl⟩, ?_⟩
  have himg := (toLpHomeomorph n).image_connectedComponentIn
    (s := (toLpHomeomorph n) ⁻¹' A) (x := x.ofLp) hxA
  rw [(toLpHomeomorph n).image_preimage A] at himg; exact himg
/-- The type `ConnectedComponents A` of connected components of semi-algebraic $A$ is finite. -/
theorem IsEuclidSemialgebraic.finite_connectedComponents (hA : IsEuclidSemialgebraic A) :
    Finite (ConnectedComponents A) := by
  have := hA.finite_image_connectedComponentIn.to_subtype
  let g : A → _root_.connectedComponentIn A '' A :=
    fun x ↦ ⟨_root_.connectedComponentIn A x.1, x.1, x.2, rfl⟩
  let Φ : ConnectedComponents A → _root_.connectedComponentIn A '' A :=
    Quotient.lift g fun x y hxy ↦ Subtype.ext <| by
      change _root_.connectedComponentIn A x.1 = _root_.connectedComponentIn A y.1
      rw [connectedComponentIn_eq_image x.2, connectedComponentIn_eq_image y.2]
      exact congrArg (Subtype.val '' ·) hxy
  refine Finite.of_injective Φ fun c₁ c₂ hΦ ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
  have heq : _root_.connectedComponentIn A x.1 = _root_.connectedComponentIn A y.1 :=
    congrArg Subtype.val hΦ
  have hx_mem : x.1 ∈ _root_.connectedComponentIn A y.1 := heq ▸ mem_connectedComponentIn x.2
  rw [connectedComponentIn_eq_image y.2] at hx_mem
  obtain ⟨z, hz, hzx⟩ := hx_mem; obtain rfl : z = x := Subtype.ext hzx
  have hz' : z ∈ connectedComponent y := by simpa using hz
  exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hz').symm

/-- The domain of a semi-algebraic map on $A$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicOn.domain (hF : IsEuclidSemialgebraicOn F A) :
    IsEuclidSemialgebraic A := hF.1
/-- Restriction of a semi-algebraic map to a semi-algebraic subset. -/
theorem IsEuclidSemialgebraicOn.mono (hF : IsEuclidSemialgebraicOn F B)
    (hA : IsEuclidSemialgebraic A) (hAB : A ⊆ B) : IsEuclidSemialgebraicOn F A :=
  isEuclidSemialgebraicOn_iff_tauCeti.mpr
    ((isEuclidSemialgebraicOn_iff_tauCeti.mp hF).mono hA (preimage_mono hAB))
/-- Restriction of a global semi-algebraic map to any semi-algebraic set $A$. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraicOn (hF : IsEuclidSemialgebraicMap F)
    (hA : IsEuclidSemialgebraic A) : IsEuclidSemialgebraicOn F A := hF.mono hA (subset_univ A)
/-- Congruence of `IsEuclidSemialgebraicOn` under equality on $A$. -/
theorem IsEuclidSemialgebraicOn.congr (hF : IsEuclidSemialgebraicOn F A) (h : A.EqOn F G) :
    IsEuclidSemialgebraicOn G A := isEuclidSemialgebraicOn_iff_tauCeti.mpr <|
  (isEuclidSemialgebraicOn_iff_tauCeti.mp hF).congr fun _ hu ↦ congrArg WithLp.ofLp (h hu)
/-- The identity map on $\mathbb{R}^n$ is semi-algebraic. -/
theorem isEuclidSemialgebraicMap_id :
    IsEuclidSemialgebraicMap (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [isEuclidSemialgebraicMap_iff_tauCeti]; exact TauCeti.isSemialgebraicMap_id
/-- Constant maps between Euclidean spaces are semi-algebraic. -/
theorem isEuclidSemialgebraicMap_const (c : EuclideanSpace ℝ (Fin m)) :
    IsEuclidSemialgebraicMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  rw [isEuclidSemialgebraicMap_iff_tauCeti]; exact TauCeti.isSemialgebraicMap_const c.ofLp
/-- Composition of domain-restricted semi-algebraic maps on Euclidean spaces. -/
theorem IsEuclidSemialgebraicOn.comp {H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {T : Set (EuclideanSpace ℝ (Fin m))} (hH : IsEuclidSemialgebraicOn H T)
    (hF : IsEuclidSemialgebraicOn F A) (hmaps : MapsTo F A T) :
    IsEuclidSemialgebraicOn (H ∘ F) A := by
  rw [isEuclidSemialgebraicOn_iff_tauCeti] at hH hF ⊢
  simpa [Function.comp_def] using hH.comp hF fun u hu ↦ by simpa using hmaps hu
/-- Composition of global semi-algebraic maps on Euclidean spaces. -/
theorem IsEuclidSemialgebraicMap.comp {H : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    (hH : IsEuclidSemialgebraicMap H) (hF : IsEuclidSemialgebraicMap F) :
    IsEuclidSemialgebraicMap (H ∘ F) := IsEuclidSemialgebraicOn.comp hH hF (mapsTo_univ _ _)

/-- Coordinatewise `TauCeti.IsUnarySemialgebraicOn` characterization of semi-algebraic curves. -/
theorem isEuclidSemialgebraicOn_curve_iff {φ : ℝ → EuclideanSpace ℝ (Fin n)} {D : Set ℝ} :
    IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
      {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ D} ↔
      TauCeti.IsSemialgebraic {u : Fin 1 → ℝ | u 0 ∈ D} ∧
        ∀ j : Fin n, TauCeti.IsUnarySemialgebraicOn (fun t ↦ φ t j) D := by
  rw [isEuclidSemialgebraicOn_iff_tauCeti, TauCeti.isSemialgebraicOn_pi_iff]; rfl

/-- Composing a semi-algebraic map $F$ with a semi-algebraic curve $\varphi$ yields unary
semi-algebraic components $t \mapsto F(\varphi(t))_i$. -/
theorem IsEuclidSemialgebraicOn.isUnarySemialgebraicOn_comp_curve
    (hF : IsEuclidSemialgebraicOn F A) {φ : ℝ → EuclideanSpace ℝ (Fin n)} {D : Set ℝ}
    (hφ : IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
      {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ D})
    (hmaps : ∀ t ∈ D, φ t ∈ A) (i : Fin m) :
    TauCeti.IsUnarySemialgebraicOn (fun t ↦ F (φ t) i) D :=
  (isEuclidSemialgebraicOn_curve_iff.mp (hF.comp hφ fun s hs ↦ hmaps (s 0) hs)).2 i

/-- The squared Euclidean norm $t \mapsto \|\varphi(t)\|^2$ along a semi-algebraic curve is unary
semi-algebraic. -/
theorem isUnarySemialgebraicOn_norm_sq_curve {φ : ℝ → EuclideanSpace ℝ (Fin n)} {D : Set ℝ}
    (hφ : IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
      {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ D}) :
    TauCeti.IsUnarySemialgebraicOn (fun t ↦ ‖φ t‖ ^ 2) D := by
  obtain ⟨hD, hcoord⟩ := isEuclidSemialgebraicOn_curve_iff.mp hφ
  refine (TauCeti.isUnarySemialgebraicOn_finset_sum Finset.univ hD fun j _ ↦
    (hcoord j).pow 2).congr fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ (Real.norm_eq_abs _ ▸ sq_abs (φ t j)).symm

end Semialgebraic

/-! ### 3. Polynomial Maps on Euclidean Space and Component Gradients -/

section PolynomialMaps
variable {n m : ℕ} {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Evaluation of an $m$-tuple of multivariate polynomials on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polyEvalMap (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x.ofLp (p i))
theorem polyEvalMap_def (p : Fin m → MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEvalMap p x = WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x.ofLp (p i)) := rfl
@[simp, grind =] theorem polyEvalMap_apply (p : Fin m → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    polyEvalMap p x i = MvPolynomial.eval x.ofLp (p i) := rfl

/-- A map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is a *polynomial map* if each coordinate
function $x \mapsto f_i(x)$ is given by evaluating a multivariate polynomial. -/
def IsPolynomialMap (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ p : Fin m → MvPolynomial (Fin n) ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m,
    f x i = MvPolynomial.eval x.ofLp (p i)
theorem isPolynomialMap_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsPolynomialMap f = (∃ p : Fin m → MvPolynomial (Fin n) ℝ,
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, f x i = MvPolynomial.eval x.ofLp (p i)) := rfl
theorem isPolynomialMap_iff_exists_polyEvalMap :
    IsPolynomialMap f ↔ ∃ p : Fin m → MvPolynomial (Fin n) ℝ, f = polyEvalMap p := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, funext fun x ↦ by ext i; exact hp x i⟩, ?_⟩
  rintro ⟨p, rfl⟩; exact ⟨p, fun _ _ ↦ rfl⟩

@[simp] theorem isPolynomialMap_polyEvalMap (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsPolynomialMap (polyEvalMap p) := ⟨p, fun _ _ ↦ rfl⟩
@[simp] theorem isPolynomialMap_id :
    IsPolynomialMap (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
  ⟨fun i ↦ X i, fun _ _ ↦ by simp⟩
@[simp] theorem isPolynomialMap_const (c : EuclideanSpace ℝ (Fin m)) :
    IsPolynomialMap (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := ⟨fun i ↦ C (c i), fun _ _ ↦ by simp⟩

/-- Pointwise sum of polynomial maps. -/
theorem IsPolynomialMap.add (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap (f + g) :=
  let ⟨p, hp⟩ := hf; let ⟨q, hq⟩ := hg; ⟨fun i ↦ p i + q i, fun x i ↦ by simp [hp x i, hq x i]⟩
/-- Pointwise difference of polynomial maps. -/
theorem IsPolynomialMap.sub (hf : IsPolynomialMap f) (hg : IsPolynomialMap g) :
    IsPolynomialMap (f - g) :=
  let ⟨p, hp⟩ := hf; let ⟨q, hq⟩ := hg; ⟨fun i ↦ p i - q i, fun x i ↦ by simp [hp x i, hq x i]⟩
/-- Pointwise negation of a polynomial map. -/
theorem IsPolynomialMap.neg (hf : IsPolynomialMap f) : IsPolynomialMap (-f) :=
  let ⟨p, hp⟩ := hf; ⟨fun i ↦ -p i, fun x i ↦ by simp [hp x i]⟩
/-- Scalar multiple of a polynomial map. -/
theorem IsPolynomialMap.smul (c : ℝ) (hf : IsPolynomialMap f) : IsPolynomialMap (c • f) :=
  let ⟨p, hp⟩ := hf; ⟨fun i ↦ C c * p i, fun x i ↦ by simp [hp x i]⟩

/-- Appending $\|x\|^2$ to a polynomial map $f$ gives a polynomial map into $\mathbb{R}^{m+1}$. -/
theorem IsPolynomialMap.snoc_norm_sq (hf : IsPolynomialMap f) :
    IsPolynomialMap (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (Fin.snoc (f x).ofLp (‖x‖ ^ 2))) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Fin.snoc p (∑ j : Fin n, X j ^ 2),
    fun x i ↦ Fin.lastCases ?_ (fun k ↦ by simp [hp x k]) i⟩
  change Fin.snoc (α := fun _ ↦ ℝ) (f x).ofLp (‖x‖ ^ 2) (Fin.last m) = _
  simp only [Fin.snoc_last, map_sum, map_pow, eval_X, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs _ ▸ sq_abs (x j)

private lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => convert hp.add hq using 1; ext x; simp
  | mul_X p j hp => convert hp.mul (coordCLM n j).contDiff using 1; ext x; simp [coordCLM]

/-- Every polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is $C^\infty$. -/
theorem IsPolynomialMap.contDiff (hf : IsPolynomialMap f) {k : WithTop ℕ∞} : ContDiff ℝ k f := by
  obtain ⟨p, rfl⟩ := isPolynomialMap_iff_exists_polyEvalMap.mp hf
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (p i))
/-- Every component $x \mapsto f_i(x)$ of a polynomial map is $C^\infty$. -/
theorem IsPolynomialMap.contDiff_apply (hf : IsPolynomialMap f) (i : Fin m) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ f x i) := (coordCLM m i).contDiff.comp hf.contDiff
/-- Every polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is Fréchet differentiable. -/
theorem IsPolynomialMap.differentiable (hf : IsPolynomialMap f) : Differentiable ℝ f :=
  (hf.contDiff (k := ⊤)).differentiable (by simp)
/-- Every component $x \mapsto f_i(x)$ of a polynomial map is differentiable. -/
theorem IsPolynomialMap.differentiable_apply (hf : IsPolynomialMap f) (i : Fin m) :
    Differentiable ℝ (fun x ↦ f x i) := (hf.contDiff_apply i (k := ⊤)).differentiable (by simp)
/-- Every polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is continuous. -/
theorem IsPolynomialMap.continuous (hf : IsPolynomialMap f) : Continuous f :=
  (hf.contDiff (k := ⊤)).continuous
/-- Every polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ is a semi-algebraic map. -/
theorem IsPolynomialMap.isEuclidSemialgebraicMap (hf : IsPolynomialMap f) :
    IsEuclidSemialgebraicMap f := by
  obtain ⟨p, rfl⟩ := isPolynomialMap_iff_exists_polyEvalMap.mp hf
  rw [isEuclidSemialgebraicMap_iff_tauCeti]; exact TauCeti.isSemialgebraicMap_eval p

private lemma hasFDerivAt_mvPolynomial_eval_clm (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp p)
      (∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p) • coordCLM n j) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (C a)) •
        coordCLM n j) = 0 := by simp
    rw [h0]; simpa only [eval_C] using (hasFDerivAt_const (𝕜 := ℝ) a x)
  | add p q hp hq =>
    have hsum : (∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j (p + q)) •
        coordCLM n j) =
      (∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p) • coordCLM n j) +
        ∑ j : Fin n, MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j q) • coordCLM n j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [add_smul]
    have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp (p + q)) =
        fun y ↦ MvPolynomial.eval y.ofLp p + MvPolynomial.eval y.ofLp q :=
      funext fun _ ↦ map_add _ _ _
    rw [hsum, hfn]; exact hp.add hq
  | mul_X p i hp =>
    have hmul := hp.mul (coordCLM n i).hasFDerivAt
    have heval : (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp (p * X i)) =
        fun y ↦ MvPolynomial.eval y.ofLp p * coordCLM n i y := funext fun y ↦ by simp [coordCLM]
    rw [heval]; refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      add_apply, coordCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · symm; rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hci; simp [Pi.single_eq_of_ne hci.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      change x.ofLp i * (MvPolynomial.eval x.ofLp (MvPolynomial.pderiv c p) * v.ofLp c) =
        x.ofLp i * MvPolynomial.eval x.ofLp (MvPolynomial.pderiv c p) * v.ofLp c
      ring

/-- Explicit Euclidean gradient of a multivariate polynomial via `MvPolynomial.pderiv`. -/
theorem hasGradientAt_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp p)
      (polyEvalMap (fun j ↦ MvPolynomial.pderiv j p) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_mvPolynomial_eval_clm p x).congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      coordCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, polyEvalMap_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Formula for `gradient` of a multivariate polynomial on `EuclideanSpace ℝ (Fin n)`. -/
theorem gradient_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp p) x =
      polyEvalMap (fun j ↦ MvPolynomial.pderiv j p) x :=
  (hasGradientAt_mvPolynomial_eval p x).gradient
@[simp] theorem gradient_mvPolynomial_eval_apply (p : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y.ofLp p) x j =
      MvPolynomial.eval x.ofLp (MvPolynomial.pderiv j p) := by
  rw [gradient_mvPolynomial_eval, polyEvalMap_apply]

/-- For every polynomial map $f \colon \mathbb{R}^n \to \mathbb{R}^m$ and index $i$,
$x \mapsto \nabla f_i(x)$ is again a polynomial map $\mathbb{R}^n \to \mathbb{R}^n$. -/
theorem IsPolynomialMap.isPolynomialMap_gradient (hf : IsPolynomialMap f) (i : Fin m) :
    IsPolynomialMap (fun x ↦ gradient (fun y ↦ f y i) x) := by
  obtain ⟨p, hp⟩ := hf
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ f y i) =
      fun y ↦ MvPolynomial.eval y.ofLp (p i) := funext fun y ↦ hp y i
  rw [hfun]
  exact ⟨fun j ↦ MvPolynomial.pderiv j (p i), fun x j ↦ gradient_mvPolynomial_eval_apply (p i) x j⟩
/-- Component gradients $x \mapsto \nabla f_i(x)$ of a polynomial map $f$ are semi-algebraic. -/
theorem IsPolynomialMap.isEuclidSemialgebraicMap_gradient (hf : IsPolynomialMap f) (i : Fin m) :
    IsEuclidSemialgebraicMap (fun x ↦ gradient (fun y ↦ f y i) x) :=
  (hf.isPolynomialMap_gradient i).isEuclidSemialgebraicMap
/-- Componentwise inner-product formula $(Df(x)v)_i = \langle \nabla f_i(x), v \rangle$. -/
theorem fderiv_apply_eq_inner_gradient {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (fderiv ℝ f x v) i = inner ℝ (gradient (fun y ↦ f y i) x) v := by
  rw [inner_gradient_left]
  change (coordCLM m i) (fderiv ℝ f x v) = fderiv ℝ ((coordCLM m i) ∘ f) x v
  rw [fderiv_comp x (coordCLM m i).differentiableAt hf, (coordCLM m i).fderiv,
    ContinuousLinearMap.comp_apply]
/-- The Euclidean gradient of $x \mapsto \|x\|^2$ on $\mathbb{R}^n$ is $2x$. -/
theorem gradient_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y ↦ MvPolynomial.eval y.ofLp (∑ k : Fin n, X k ^ 2) := by
    ext y; simp only [EuclideanSpace.norm_sq_eq, map_sum, map_pow, eval_X]
    exact Finset.sum_congr rfl fun k _ ↦ Real.norm_eq_abs _ ▸ sq_abs (y k)
  rw [heq, gradient_mvPolynomial_eval]; ext j; simp [Pi.single_apply]

end PolynomialMaps

/-! ### 4. Tarski–Seidenberg Theorem and Quantifier Elimination -/

section TarskiSeidenberg
variable {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {A S : Set (EuclideanSpace ℝ (Fin n))} {B T : Set (EuclideanSpace ℝ (Fin m))}
  {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}

/-- **Tarski–Seidenberg Theorem (image on domain)**: if $F$ is semi-algebraic on $A$, then $F(A)$
is semi-algebraic. -/
theorem IsEuclidSemialgebraicOn.isEuclidSemialgebraic_image (hF : IsEuclidSemialgebraicOn F A) :
    IsEuclidSemialgebraic (F '' A) := by
  rw [isEuclidSemialgebraicOn_iff_tauCeti] at hF; rw [isEuclidSemialgebraic_iff]
  convert hF.isSemialgebraic_image using 1; ext v; simp only [mem_preimage, mem_image]
  exact ⟨fun ⟨x, hx, hFx⟩ ↦ ⟨x.ofLp, hx, by rw [WithLp.toLp_ofLp, hFx]⟩,
    fun ⟨u, hu, hFu⟩ ↦ ⟨WithLp.toLp 2 u, hu, by rw [← hFu, WithLp.toLp_ofLp]⟩⟩
/-- **Tarski–Seidenberg Theorem (direct image)** for semi-algebraic maps. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_image (hF : IsEuclidSemialgebraicMap F)
    (hS : IsEuclidSemialgebraic S) : IsEuclidSemialgebraic (F '' S) :=
  (hF.isEuclidSemialgebraicOn hS).isEuclidSemialgebraic_image
/-- **Tarski–Seidenberg Theorem (restricted preimage)**: $A \cap F^{-1}(T)$ is semi-algebraic. -/
theorem IsEuclidSemialgebraicOn.isEuclidSemialgebraic_inter_preimage
    (hF : IsEuclidSemialgebraicOn F A) (hT : IsEuclidSemialgebraic T) :
    IsEuclidSemialgebraic (A ∩ F ⁻¹' T) := by
  rw [isEuclidSemialgebraicOn_iff_tauCeti] at hF; rw [isEuclidSemialgebraic_iff]
  convert hF.isSemialgebraic_inter_preimage hT using 1; ext u; rfl
/-- **Tarski–Seidenberg Theorem (inverse image)** for semi-algebraic maps. -/
theorem IsEuclidSemialgebraicMap.isEuclidSemialgebraic_preimage (hF : IsEuclidSemialgebraicMap F)
    (hT : IsEuclidSemialgebraic T) : IsEuclidSemialgebraic (F ⁻¹' T) := by
  simpa using (hF.isEuclidSemialgebraicOn isEuclidSemialgebraic_univ
    ).isEuclidSemialgebraic_inter_preimage hT
/-- **Existential quantifier elimination** on Euclidean spaces. -/
theorem isEuclidSemialgebraic_setOf_exists (hA : IsEuclidSemialgebraic A)
    (hB : IsEuclidSemialgebraic B) (hC : IsEuclidProdSemialgebraic C) :
    IsEuclidSemialgebraic {x ∈ A | ∃ y ∈ B, (x, y) ∈ C} := by
  rw [isEuclidProdSemialgebraic_iff_sum] at hC; rw [isEuclidSemialgebraic_iff]
  convert ((hA.preimage_sumArrowEquivProdArrow_prod hB).inter hC).setOf_exists_sumElim using 1
  ext u
  simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨huA, y, hyB, huyC⟩ ↦ ⟨y.ofLp, ⟨huA, hyB⟩, huyC⟩,
    fun ⟨v, ⟨⟨huA, hvB⟩, huvC⟩⟩ ↦ ⟨huA, WithLp.toLp 2 v, hvB, huvC⟩⟩
/-- **Universal quantifier elimination** on Euclidean spaces. -/
theorem isEuclidSemialgebraic_setOf_forall (hA : IsEuclidSemialgebraic A)
    (hB : IsEuclidSemialgebraic B) (hC : IsEuclidProdSemialgebraic C) :
    IsEuclidSemialgebraic {x ∈ A | ∀ y ∈ B, (x, y) ∈ C} := by
  have hC_compl : IsEuclidProdSemialgebraic Cᶜ := TauCeti.IsSemialgebraic.compl hC
  have heq : ({x ∈ A | ∀ y ∈ B, (x, y) ∈ C})ᶜ = Aᶜ ∪ {x ∈ A | ∃ y ∈ B, (x, y) ∈ Cᶜ} := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [← isEuclidSemialgebraic_compl_iff, heq]
  exact hA.compl.union (isEuclidSemialgebraic_setOf_exists hA hB hC_compl)

end TarskiSeidenberg

/-! ### 5. Dimension of Semi-Algebraic Sets -/

section Dimension
variable {n m : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}

/-- The *dimension* $\dim A \in \mathrm{WithBot}\,\mathbb{N}_\infty$ of $A \subseteq \mathbb{R}^n$.
-/
noncomputable def euclidSemialgebraicDim (A : Set (EuclideanSpace ℝ (Fin n))) : WithBot ℕ∞ :=
  TauCeti.semialgebraicDim (WithLp.toLp 2 ⁻¹' A)
theorem euclidSemialgebraicDim_def (A : Set (EuclideanSpace ℝ (Fin n))) :
    euclidSemialgebraicDim A = TauCeti.semialgebraicDim (WithLp.toLp 2 ⁻¹' A) := rfl
@[simp, grind =] theorem euclidSemialgebraicDim_empty :
    euclidSemialgebraicDim (∅ : Set (EuclideanSpace ℝ (Fin n))) = ⊥ :=
  TauCeti.semialgebraicDim_empty
@[simp] theorem euclidSemialgebraicDim_eq_bot_iff : euclidSemialgebraicDim A = ⊥ ↔ A = ∅ := by
  rw [euclidSemialgebraicDim_def, TauCeti.semialgebraicDim_eq_bot_iff]
  exact ⟨fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦
    eq_empty_iff_forall_notMem.mp h x.ofLp hx, fun h ↦ by simp [h]⟩
@[simp] theorem euclidSemialgebraicDim_univ :
    euclidSemialgebraicDim (univ : Set (EuclideanSpace ℝ (Fin n))) = n :=
  TauCeti.semialgebraicDim_univ
/-- Monotonicity of `euclidSemialgebraicDim` under set inclusion. -/
theorem euclidSemialgebraicDim_mono (h : A ⊆ B) :
    euclidSemialgebraicDim A ≤ euclidSemialgebraicDim B :=
  TauCeti.semialgebraicDim_mono (preimage_mono h)
/-- Every subset of $\mathbb{R}^n$ has dimension at most $n$. -/
theorem euclidSemialgebraicDim_le (A : Set (EuclideanSpace ℝ (Fin n))) :
    euclidSemialgebraicDim A ≤ n := TauCeti.semialgebraicDim_le _
/-- Every nonempty subset of $\mathbb{R}^n$ has natural-number dimension $d \le n$. -/
theorem exists_natCast_eq_euclidSemialgebraicDim (hne : A.Nonempty) :
    ∃ d ≤ n, euclidSemialgebraicDim A = d :=
  TauCeti.exists_natCast_eq_semialgebraicDim (hne.preimage (toLpHomeomorph n).surjective)

/-- **Dimension under semi-algebraic maps**: $\dim f(A) \le \dim A$. -/
theorem IsEuclidSemialgebraicOn.euclidSemialgebraicDim_image_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : IsEuclidSemialgebraicOn f A) :
    euclidSemialgebraicDim (f '' A) ≤ euclidSemialgebraicDim A := by
  rw [isEuclidSemialgebraicOn_iff_tauCeti] at hf
  let s : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' A
  let g : (Fin n → ℝ) → Fin m → ℝ := fun u ↦ (f (WithLp.toLp 2 u)).ofLp
  have himg : WithLp.toLp 2 ⁻¹' (f '' A) = g '' s := by
    ext v; simp only [s, g, mem_preimage, mem_image]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.ofLp, hx, by rw [WithLp.toLp_ofLp, hfx]⟩,
      fun ⟨u, hu, hgu⟩ ↦ ⟨WithLp.toLp 2 u, hu, by rw [← hgu, WithLp.toLp_ofLp]⟩⟩
  rw [euclidSemialgebraicDim_def, euclidSemialgebraicDim_def, himg]
  change TauCeti.semialgebraicDim (g '' s) ≤ TauCeti.semialgebraicDim s
  let G : Set (Fin (n + m) → ℝ) := Fin.appendEquiv n m '' s.graphOn g
  have hmem (z : Fin (n + m) → ℝ) : z ∈ G ↔
      (z ∘ Fin.castAdd m) ∈ s ∧ g (z ∘ Fin.castAdd m) = z ∘ Fin.natAdd n := by
    simp [G, Equiv.image_eq_preimage_symm, mem_graphOn, comp_def]
  have hG : TauCeti.IsSemialgebraic G := by
    have hset : G = (fun z : Fin (n + m) → ℝ ↦ z ∘ (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)))
        ⁻¹' (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹' s.graphOn g) := by
      ext z; rw [hmem]
      change _ ↔ (z ∘ (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))) ∈
        Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹' s.graphOn g
      rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_graphOn]; rfl
    rw [hset]; exact hf.graph.preimage_comp _
  have hsingle (u : Fin n → ℝ) : {z ∈ G | z ∘ Fin.castAdd m = u}.Finite :=
    (finite_singleton (Fin.append u (g u))).subset fun z ⟨hz, hzu⟩ ↦
      (Fin.append_castAdd_natAdd (f := z)).symm.trans
        (congrArg₂ Fin.append hzu (((hmem z).1 hz).2.symm.trans (congrArg g hzu)))
  have hleft : (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.castAdd m) '' G = s := by
    simp [G, image_image, comp_def]
  have hright : (fun z : Fin (n + m) → ℝ ↦ z ∘ Fin.natAdd n) '' G = g '' s := by
    simp [G, image_image, comp_def]
  rw [← hright, ← hleft, hG.semialgebraicDim_image_comp_of_finite (Fin.castAdd m) hsingle]
  exact hG.semialgebraicDim_image_comp_le (Fin.natAdd n)

/-- **Boundary dimension drop**: $\dim(\mathrm{cl}\,A \setminus A) < \dim A$ for nonempty $A$. -/
theorem IsEuclidSemialgebraic.euclidSemialgebraicDim_closure_sdiff_lt
    (hA : IsEuclidSemialgebraic A) (hne : A.Nonempty) :
    euclidSemialgebraicDim (_root_.closure A \ A) < euclidSemialgebraicDim A := by
  have hpre : WithLp.toLp 2 ⁻¹' (_root_.closure A \ A) =
      _root_.closure (WithLp.toLp 2 ⁻¹' A) \ (WithLp.toLp 2 ⁻¹' A) := by
    change (toLpHomeomorph n) ⁻¹' (_root_.closure A \ A) = _
    rw [preimage_sdiff, (toLpHomeomorph n).preimage_closure]; rfl
  rw [euclidSemialgebraicDim_def, euclidSemialgebraicDim_def, hpre]
  exact hA.semialgebraicDim_closure_sdiff_lt (hne.preimage (toLpHomeomorph n).surjective)
/-- **Dimension of the closure**: $\dim \mathrm{cl}\,A = \dim A$. -/
theorem IsEuclidSemialgebraic.euclidSemialgebraicDim_closure
    (hA : IsEuclidSemialgebraic A) :
    euclidSemialgebraicDim (_root_.closure A) = euclidSemialgebraicDim A := by
  change TauCeti.semialgebraicDim ((toLpHomeomorph n) ⁻¹' _root_.closure A) = _
  rw [(toLpHomeomorph n).preimage_closure]; exact hA.semialgebraicDim_closure
/-- **Dimension of finite unions**: $\dim(A \cup B) = \max\{\dim A, \dim B\}$. -/
theorem IsEuclidSemialgebraic.euclidSemialgebraicDim_union (hA : IsEuclidSemialgebraic A)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    euclidSemialgebraicDim (A ∪ B) = max (euclidSemialgebraicDim A) (euclidSemialgebraicDim B) :=
  hA.semialgebraicDim_union (WithLp.toLp 2 ⁻¹' B)
/-- For semi-algebraic $A \subseteq \mathbb{R}^n$, $\dim A < n$ iff $\mathrm{int}\,A = \emptyset$.
-/
theorem IsEuclidSemialgebraic.euclidSemialgebraicDim_lt_iff_interior_eq_empty
    (hA : IsEuclidSemialgebraic A) : euclidSemialgebraicDim A < n ↔ _root_.interior A = ∅ := by
  have hint : (_root_.interior (WithLp.toLp 2 ⁻¹' A)).Nonempty ↔ (_root_.interior A).Nonempty := by
    change (_root_.interior ((toLpHomeomorph n) ⁻¹' A)).Nonempty ↔ _
    rw [← (toLpHomeomorph n).preimage_interior]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨toLpHomeomorph n u, hu⟩,
      fun ⟨x, hx⟩ ↦ ⟨(toLpHomeomorph n).symm x, by simpa using hx⟩⟩
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ not_nonempty_iff_eq_empty.mp fun hneA ↦
      hne (hA.semialgebraicDim_eq_natCast_iff_interior_nonempty.mpr (hint.mpr hneA)),
    fun hemp ↦ ⟨euclidSemialgebraicDim_le A, fun heq ↦
      (hint.mp (hA.semialgebraicDim_eq_natCast_iff_interior_nonempty.mp heq)).ne_empty hemp⟩⟩
/-- For $n \ge 1$, $A \subseteq \mathbb{R}^n$ satisfies $\dim A \le n - 1$ iff $\dim A < n$. -/
theorem euclidSemialgebraicDim_le_pred_iff_lt (hn : 1 ≤ n) :
    euclidSemialgebraicDim A ≤ ((n - 1 : ℕ) : WithBot ℕ∞) ↔ euclidSemialgebraicDim A < n := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨d, _, hd⟩ := exists_natCast_eq_euclidSemialgebraicDim hne
    rw [hd]; norm_cast; omega
/-- Semi-algebraic $A \subseteq \mathbb{R}^n$ of dimension $< n$ lies in $\{P = 0\}$ ($P \ne 0$). -/
theorem IsEuclidSemialgebraic.exists_ne_zero_polynomial_of_euclidSemialgebraicDim_lt
    (hA : IsEuclidSemialgebraic A) (hdim : euclidSemialgebraicDim A < n) :
    ∃ P : MvPolynomial (Fin n) ℝ, P ≠ 0 ∧ ∀ x ∈ A, MvPolynomial.eval x.ofLp P = 0 := by
  have hint_A := hA.euclidSemialgebraicDim_lt_iff_interior_eq_empty.mp hdim
  have hint : _root_.interior (WithLp.toLp 2 ⁻¹' A) = ∅ := by
    change _root_.interior ((toLpHomeomorph n) ⁻¹' A) = ∅
    rw [← (toLpHomeomorph n).preimage_interior, hint_A, preimage_empty]
  obtain ⟨P, hPne, hPzero⟩ := hA.exists_ne_zero_polynomial_of_interior_eq_empty hint
  exact ⟨P, hPne, fun x hx ↦ hPzero x.ofLp hx⟩
/-- The zero locus of a nonzero polynomial $P \ne 0$ in $\mathbb{R}^m$ has dimension $< m$. -/
theorem euclidSemialgebraicDim_zeroLocus_lt {P : MvPolynomial (Fin m) ℝ} (hP : P ≠ 0) :
    IsEuclidSemialgebraic {x : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval x.ofLp P = 0} ∧
      euclidSemialgebraicDim {x : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval x.ofLp P = 0} < m :=
by
  have hZ : IsEuclidSemialgebraic
      {x : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval x.ofLp P = 0} :=
    TauCeti.isSemialgebraic_eval_eq_zero P
  refine ⟨hZ, hZ.euclidSemialgebraicDim_lt_iff_interior_eq_empty.mpr ?_⟩
  rw [eq_empty_iff_forall_notMem]; intro x hx
  have hnhds : {u : Fin m → ℝ | MvPolynomial.eval u P = 0} ∈ 𝓝 x.ofLp :=
    (toLpHomeomorph m).continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨u, hu0, hune⟩ :=
    mem_closure_iff_nhds.mp (P.dense_setOf_eval_ne_zero hP x.ofLp) _ hnhds
  exact hune hu0

/-- For $m \ge 1$, the zero locus of $P \ne 0$ in $\mathbb{R}^m$ has dimension at most $m - 1$. -/
theorem euclidSemialgebraicDim_zeroLocus_le_pred (hm : 1 ≤ m) {P : MvPolynomial (Fin m) ℝ}
    (hP : P ≠ 0) :
    euclidSemialgebraicDim {x : EuclideanSpace ℝ (Fin m) | MvPolynomial.eval x.ofLp P = 0} ≤
      ((m - 1 : ℕ) : WithBot ℕ∞) :=
  (euclidSemialgebraicDim_le_pred_iff_lt hm).mpr (euclidSemialgebraicDim_zeroLocus_lt hP).2

end Dimension

/-! ### 6. Curve Selection Lemma at Infinity -/

section CurveSelection

private def erealTargetCond : EReal → ℝ → ℝ → Prop
  | ⊥, τ, v => τ * v < -1
  | (r : ℝ), τ, v => (v - r) ^ 2 < τ ^ 2
  | ⊤, τ, v => 1 < τ * v
@[simp] private lemma erealTargetCond_bot (τ v : ℝ) : erealTargetCond ⊥ τ v ↔ τ * v < -1 := Iff.rfl
@[simp] private lemma erealTargetCond_coe (r τ v : ℝ) :
    erealTargetCond (r : EReal) τ v ↔ (v - r) ^ 2 < τ ^ 2 := Iff.rfl
@[simp] private lemma erealTargetCond_top (τ v : ℝ) : erealTargetCond ⊤ τ v ↔ 1 < τ * v := Iff.rfl

private lemma isSemialgebraic_erealTargetCond (y : EReal) :
    TauCeti.IsSemialgebraic {w : Fin 2 → ℝ | erealTargetCond y (w 0) (w 1)} := by
  cases y with
  | bot =>
    convert TauCeti.isSemialgebraic_eval_lt (X 0 * X 1) (-1 : MvPolynomial (Fin 2) ℝ) using 1
    ext w; simp
  | coe r =>
    convert TauCeti.isSemialgebraic_eval_lt ((X 1 - C r) ^ 2) (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)
      using 1
    ext w; simp
  | top =>
    convert TauCeti.isSemialgebraic_eval_lt (1 : MvPolynomial (Fin 2) ℝ) (X 0 * X 1) using 1
    ext w; simp

private lemma eventually_erealTargetCond {v : ℕ → ℝ} {y : EReal} {τ : ℝ} (hτ : 0 < τ)
    (hlim : Tendsto (fun l ↦ (v l : EReal)) atTop (𝓝 y)) :
    ∀ᶠ l in atTop, erealTargetCond y τ (v l) := by
  cases y with
  | bot =>
    filter_upwards [hlim.eventually (Iio_mem_nhds (EReal.bot_lt_coe (-1 / τ)))] with l hl
    have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hl) hτ
    rw [mul_div_cancel₀ _ hτ.ne'] at hmul; exact hmul
  | coe r =>
    have hmem : Set.Ioo ((r - τ : ℝ) : EReal) ((r + τ : ℝ) : EReal) ∈ 𝓝 (r : EReal) :=
      Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)) (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [hlim.eventually hmem] with l hl
    have hlo : r - τ < v l := EReal.coe_lt_coe_iff.mp hl.1
    have hhi : v l < r + τ := EReal.coe_lt_coe_iff.mp hl.2
    exact sq_lt_sq.mpr (by rw [abs_lt, abs_of_pos hτ]; exact ⟨by linarith, by linarith⟩)
  | top =>
    filter_upwards [hlim.eventually (Ioi_mem_nhds (EReal.coe_lt_top (1 / τ)))] with l hl
    have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hl) hτ
    rw [mul_div_cancel₀ _ hτ.ne'] at hmul; exact hmul

private lemma tendsto_top_ereal_of_mul_gt_one {g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hcond : ∀ τ ∈ Set.Ioo 0 ε, 1 < τ * g τ) :
    Tendsto (fun τ ↦ (g τ : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ (not_top_lt hb).elim⟩
  cases b with
  | top => exact (lt_irrefl ⊤ hb).elim
  | bot => exact Eventually.of_forall fun τ ↦ EReal.bot_lt_coe (g τ)
  | coe M =>
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε (div_pos one_pos hB_pos))] with τ hτ
    have h1 : 1 < τ * g τ := hcond τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
    have hτB : τ * B < 1 :=
      (mul_lt_mul_of_pos_right (lt_of_lt_of_le hτ.2 (min_le_right _ _)) hB_pos).trans_eq
        (div_mul_cancel₀ 1 hB_pos.ne')
    exact EReal.coe_lt_coe_iff.mpr
      ((le_max_left M 1).trans_lt (lt_of_mul_lt_mul_left (hτB.trans h1) hτ.1.le))
private lemma tendsto_ereal_of_erealTargetCond {g : ℝ → ℝ} {y : EReal} {ε : ℝ} (hε : 0 < ε)
    (hcond : ∀ τ ∈ Set.Ioo 0 ε, erealTargetCond y τ (g τ)) :
    Tendsto (fun τ ↦ (g τ : EReal)) (𝓝[>] 0) (𝓝 y) := by
  cases y with
  | bot =>
    have hneg := tendsto_top_ereal_of_mul_gt_one (g := fun τ ↦ -g τ) hε fun τ hτ ↦ by
      have h := hcond τ hτ; rw [erealTargetCond_bot] at h; linarith
    simpa [EReal.coe_neg] using hneg.neg
  | coe r =>
    have hreal : Tendsto g (𝓝[>] 0) (𝓝 r) := Metric.tendsto_nhds.mpr fun η hη ↦ by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε hη)] with τ hτ
      have hsq : (g τ - r) ^ 2 < τ ^ 2 := hcond τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
      have habs : |g τ - r| < τ := by simpa [abs_of_pos hτ.1] using sq_lt_sq.mp hsq
      exact habs.trans (lt_of_lt_of_le hτ.2 (min_le_right _ _))
    exact (EReal.continuous_coe_iff.mpr continuous_id |>.tendsto r).comp hreal
  | top => exact tendsto_top_ereal_of_mul_gt_one hε hcond
private def curveSelectionBase {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Fin (1 + n) → ℝ) := {z | 0 < z (Fin.castAdd n 0) ∧
      (z ∘ Fin.natAdd 1) ∈ WithLp.toLp 2 ⁻¹' A ∧
      1 < z (Fin.castAdd n 0) ^ 2 * ∑ j : Fin n, z (Fin.natAdd 1 j) ^ 2}
private def curveSelectionRel {n m : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (y : Fin m → EReal) :
    Set (Fin (1 + n) → ℝ) := curveSelectionBase A ∩ ⋂ i : Fin m,
      {z ∈ curveSelectionBase A |
        erealTargetCond (y i) (z (Fin.castAdd n 0)) (f (WithLp.toLp 2 (z ∘ Fin.natAdd 1)) i)}
private lemma isSemialgebraic_curveSelectionRel {n m : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : IsEuclidSemialgebraicOn f A) (y : Fin m → EReal) :
    TauCeti.IsSemialgebraic (curveSelectionRel A f y) := by
  have hA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A) := hf.domain
  have hf_tc := isEuclidSemialgebraicOn_iff_tauCeti.mp hf
  have hA₀ : TauCeti.IsSemialgebraic (curveSelectionBase A) := by
    have h1 : TauCeti.IsSemialgebraic {z : Fin (1 + n) → ℝ | 0 < z (Fin.castAdd n 0)} := by
      simpa using TauCeti.isSemialgebraic_eval_pos (X (Fin.castAdd n 0))
    have h3 : TauCeti.IsSemialgebraic {z : Fin (1 + n) → ℝ |
        1 < z (Fin.castAdd n 0) ^ 2 * ∑ j : Fin n, z (Fin.natAdd 1 j) ^ 2} := by
      convert TauCeti.isSemialgebraic_eval_lt (1 : MvPolynomial (Fin (1 + n)) ℝ)
        (X (Fin.castAdd n 0) ^ 2 * ∑ j : Fin n, X (Fin.natAdd 1 j) ^ 2) using 1
      ext z; simp
    exact h1.inter ((hA.preimage_comp (Fin.natAdd 1)).inter h3)
  refine hA₀.inter (TauCeti.IsSemialgebraic.iInter fun i : Fin m ↦ ?_)
  have hproj : TauCeti.IsSemialgebraicOn (fun z : Fin (1 + n) → ℝ ↦ z ∘ Fin.natAdd 1)
      (curveSelectionBase A) :=
    (TauCeti.isSemialgebraicMap_eval fun j : Fin n ↦ X (Fin.natAdd 1 j)).isSemialgebraicOn hA₀
      |>.congr fun z _ ↦ by ext j; simp
  have hf_comp := hf_tc.comp hproj fun z hz ↦ hz.2.1
  have hpair : TauCeti.IsSemialgebraicOn (fun z : Fin (1 + n) → ℝ ↦
      ![z (Fin.castAdd n 0), f (WithLp.toLp 2 (z ∘ Fin.natAdd 1)) i]) (curveSelectionBase A) := by
    refine TauCeti.IsSemialgebraicOn.pi hA₀ (Fin.cases ?_ fun k ↦ ?_)
    · simpa using TauCeti.isSemialgebraicOn_eval (fun _ : Unit ↦ X (Fin.castAdd n 0)) hA₀
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      exact (TauCeti.isSemialgebraicOn_pi_iff.mp hf_comp).2 i
  convert hpair.isSemialgebraic_inter_preimage (isSemialgebraic_erealTargetCond (y i)) using 1
  ext z; simp
/-- **Curve Selection Lemma at infinity (domain-restricted version)**: if $f$ is semi-algebraic on
$A \subseteq \mathbb{R}^n$ and $x^\ell \in A$ satisfies $\|x^\ell\| \to +\infty$ and
$f(x^\ell) \to y \in (\overline{\mathbb{R}})^m$, then there exists a smooth ($C^\infty$)
semi-algebraic curve $\varphi \colon (0, \epsilon) \to \mathbb{R}^n$ in $A$ with
$\|\varphi(t)\| \to +\infty$ and $f(\varphi(t)) \to y$ as $t \to 0^+$. -/
theorem curve_selection_at_infinity_on {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : IsEuclidSemialgebraicOn f A) {x : ℕ → EuclideanSpace ℝ (Fin n)} (hxA : ∀ l, x l ∈ A)
    (hnorm : Tendsto (fun l ↦ ‖x l‖) atTop atTop) {y : Fin m → EReal}
    (hy : ∀ i, Tendsto (fun l ↦ (f (x l) i : EReal)) atTop (𝓝 (y i))) :
    ∃ ε > (0 : ℝ), ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ⊤ φ (Set.Ioo 0 ε) ∧
      IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
        {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ Set.Ioo 0 ε} ∧
      (∀ t ∈ Set.Ioo 0 ε, φ t ∈ A) ∧ Tendsto (fun t ↦ ‖φ t‖) (𝓝[>] 0) atTop ∧
      ∀ i, Tendsto (fun t ↦ (f (φ t) i : EReal)) (𝓝[>] 0) (𝓝 (y i)) := by
  obtain ⟨sel, hsel_map, hsel_spec⟩ := Real.OMinimalStructure.exists_definableMap_skolem
    (Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mpr
      (isSemialgebraic_curveSelectionRel hf y))
  have hfib : ∀ τ > (0 : ℝ), Fin.append ![τ] (sel ![τ]) ∈ curveSelectionRel A f y :=
    fun τ hτ ↦ hsel_spec ![τ] <| by
      have hnorm_ev : ∀ᶠ l in atTop, 1 < τ ^ 2 * ∑ j : Fin n, (x l j) ^ 2 := by
        filter_upwards [hnorm.eventually (eventually_gt_atTop (1 / τ))] with l hl
        have hpos : 0 < 1 / τ := div_pos one_pos hτ
        have hmul :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hl hpos.le two_ne_zero) (sq_pos_of_pos hτ)
        have h1 : τ ^ 2 * (1 / τ) ^ 2 = 1 := by field_simp [hτ.ne']
        rw [h1, EuclideanSpace.norm_sq_eq] at hmul
        exact hmul.trans_eq (congrArg (τ ^ 2 * ·) (Finset.sum_congr rfl fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]))
      obtain ⟨l, hnl, hyl⟩ :=
        (hnorm_ev.and (eventually_all.mpr fun i ↦ eventually_erealTargetCond hτ (hy i))).exists
      have hl0 : Fin.append ![τ] (x l).ofLp (Fin.castAdd n 0) = τ := Fin.append_left _ _ 0
      have hlr : Fin.append ![τ] (x l).ofLp ∘ Fin.natAdd 1 = (x l).ofLp :=
        funext fun j ↦ Fin.append_right _ _ j
      have hx_mem : (x l).ofLp ∈ WithLp.toLp 2 ⁻¹' A := hxA l
      have hzA₀ : Fin.append ![τ] (x l).ofLp ∈ curveSelectionBase A :=
        ⟨by simpa only [hl0], by simpa only [hlr] using hx_mem,
          by simpa only [hl0, Fin.append_right] using hnl⟩
      exact ⟨(x l).ofLp, hzA₀, mem_iInter.mpr fun i ↦
        ⟨hzA₀, by simpa only [hl0, hlr, WithLp.toLp_ofLp] using hyl i⟩⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦ WithLp.toLp 2 (sel ![τ])
  have hφ_unary : ∀ j : Fin n, TauCeti.IsUnarySemialgebraic (fun τ ↦ φ τ j) := fun j ↦ by
    have hdj : TauCeti.IsSemialgebraic
        {z : Fin 2 → ℝ | Fin.init z ∈ Set.univ ∧ z (Fin.last 1) = sel (Fin.init z) j} :=
      Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp (hsel_map.2 j)
    rw [TauCeti.isUnarySemialgebraic_iff, TauCeti.isUnarySemialgebraicOn_iff]
    refine TauCeti.isSemialgebraicOn_def.mpr ⟨by simp, ?_⟩
    have hset : Equiv.sumArrowEquivProdArrow (Fin 1) Unit ℝ ⁻¹'
        {u : Fin 1 → ℝ | u 0 ∈ Set.univ}.graphOn (fun (u : Fin 1 → ℝ) (_ : Unit) ↦ φ (u 0) j) =
        (fun w : Fin 1 ⊕ Unit → ℝ ↦ w ∘ ![Sum.inl 0, Sum.inr ()]) ⁻¹'
          {z : Fin 2 → ℝ | Fin.init z ∈ Set.univ ∧ z (Fin.last 1) = sel (Fin.init z) j} := by
      ext w; rw [TauCeti.mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
      simp only [mem_ofPred_eq, mem_univ, true_and, mem_preimage]
      have hinit : Fin.init (w ∘ ![Sum.inl (0 : Fin 1), Sum.inr ()]) = ![(w ∘ Sum.inl) 0] := by
        ext i; fin_cases i; rfl
      rw [hinit]; exact eq_comm
    rw [hset]; exact hdj.preimage_comp _
  choose δ hδ_pos hδ_nash using fun j : Fin n ↦
    (hφ_unary j).exists_nash_eventually Filter.univ_mem
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (Fin.cons (1 : ℝ) δ)
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ Fin.cases one_pos hδ_pos k
  have hIoo_sa : TauCeti.IsSemialgebraic {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo 0 ε} :=
    TauCeti.isSemialgebraic_fin1_of_isOpenIntervalOrRay (.Ioo 0 ε)
  have hφ_nash_ε : ∀ j : Fin n, TauCeti.IsUnaryNashOn (fun τ ↦ φ τ j) (Set.Ioo 0 ε) := fun j ↦
    (hδ_nash j).mono hIoo_sa (Set.Ioo_subset_Ioo_right (Finset.inf'_le _ (Finset.mem_univ j.succ)))
  have hS_unpack : ∀ τ > (0 : ℝ), φ τ ∈ A ∧ 1 < τ ^ 2 * ‖φ τ‖ ^ 2 ∧
      ∀ i : Fin m, erealTargetCond (y i) τ (f (φ τ) i) := fun τ hτ ↦ by
    obtain ⟨hzA₀, hzI⟩ := hfib τ hτ
    have hl0 : Fin.append ![τ] (sel ![τ]) (Fin.castAdd n 0) = τ := Fin.append_left _ _ 0
    have hlr : Fin.append ![τ] (sel ![τ]) ∘ Fin.natAdd 1 = sel ![τ] :=
      funext fun j ↦ Fin.append_right _ _ j
    refine ⟨by have hA_sel : sel ![τ] ∈ WithLp.toLp 2 ⁻¹' A := by simpa only [hlr] using hzA₀.2.1
               exact hA_sel, ?_, fun i ↦ by simpa only [hl0, hlr] using (mem_iInter.mp hzI i).2⟩
    have hn0 := hzA₀.2.2; simp only [hl0, Fin.append_right] at hn0; rw [EuclideanSpace.norm_sq_eq]
    exact hn0.trans_eq (congrArg (τ ^ 2 * ·) (Finset.sum_congr rfl fun j _ ↦
      (Real.norm_eq_abs _ ▸ sq_abs (φ τ j)).symm))
  refine ⟨ε, hε_pos, φ,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j ↦ (hφ_nash_ε j).contDiffOn ⊤),
    isEuclidSemialgebraicOn_curve_iff.mpr ⟨hIoo_sa, fun j ↦ (hφ_nash_ε j).2⟩,
    fun τ hτ ↦ (hS_unpack τ hτ.1).1, ?_, fun i ↦
      tendsto_ereal_of_erealTargetCond hε_pos fun τ hτ ↦ (hS_unpack τ hτ.1).2.2 i⟩
  rw [tendsto_atTop]; intro B
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)] with τ hτ
  have h1 : 1 < τ ^ 2 * ‖φ τ‖ ^ 2 := (hS_unpack τ hτ.1).2.1
  have hτM : τ * M < 1 :=
    (mul_lt_mul_of_pos_right hτ.2 hM_pos).trans_eq (inv_mul_cancel₀ hM_pos.ne')
  have hlt : τ * M < τ * ‖φ τ‖ := by
    have hsq : (τ * M) ^ 2 < (τ * ‖φ τ‖) ^ 2 := by
      have : (τ * M) ^ 2 < 1 := by nlinarith [mul_pos hτ.1 hM_pos]
      linarith [show (τ * ‖φ τ‖) ^ 2 = τ ^ 2 * ‖φ τ‖ ^ 2 by ring]
    nlinarith [mul_nonneg hτ.1.le (norm_nonneg (φ τ)), mul_pos hτ.1 hM_pos]
  exact (le_max_left B 1).trans (lt_of_mul_lt_mul_left hlt hτ.1.le).le
/-- **Curve Selection Lemma at infinity** for semi-algebraic maps and extended-real limits. -/
theorem curve_selection_at_infinity {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsEuclidSemialgebraic A)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : IsEuclidSemialgebraicMap f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hxA : ∀ l, x l ∈ A)
    (hnorm : Tendsto (fun l ↦ ‖x l‖) atTop atTop) {y : Fin m → EReal}
    (hy : ∀ i, Tendsto (fun l ↦ (f (x l) i : EReal)) atTop (𝓝 (y i))) :
    ∃ ε > (0 : ℝ), ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ⊤ φ (Set.Ioo 0 ε) ∧
      IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
        {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ Set.Ioo 0 ε} ∧
      (∀ t ∈ Set.Ioo 0 ε, φ t ∈ A) ∧ Tendsto (fun t ↦ ‖φ t‖) (𝓝[>] 0) atTop ∧
      ∀ i, Tendsto (fun t ↦ (f (φ t) i : EReal)) (𝓝[>] 0) (𝓝 (y i)) :=
  curve_selection_at_infinity_on (hf.isEuclidSemialgebraicOn hA) hxA hnorm hy
/-- Finite-limit specialization of the **Curve Selection Lemma at infinity** in $\mathbb{R}^m$. -/
theorem curve_selection_at_infinity_finite {n m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsEuclidSemialgebraic A)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : IsEuclidSemialgebraicMap f)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hxA : ∀ l, x l ∈ A)
    (hnorm : Tendsto (fun l ↦ ‖x l‖) atTop atTop) {y : EuclideanSpace ℝ (Fin m)}
    (hy : Tendsto (fun l ↦ f (x l)) atTop (𝓝 y)) :
    ∃ ε > (0 : ℝ), ∃ φ : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ⊤ φ (Set.Ioo 0 ε) ∧
      IsEuclidSemialgebraicOn (fun s : EuclideanSpace ℝ (Fin 1) ↦ φ (s 0))
        {s : EuclideanSpace ℝ (Fin 1) | s 0 ∈ Set.Ioo 0 ε} ∧
      (∀ t ∈ Set.Ioo 0 ε, φ t ∈ A) ∧ Tendsto (fun t ↦ ‖φ t‖) (𝓝[>] 0) atTop ∧
      Tendsto (fun t ↦ f (φ t)) (𝓝[>] 0) (𝓝 y) := by
  have hy_ereal : ∀ i : Fin m, Tendsto (fun l ↦ (f (x l) i : EReal)) atTop (𝓝 (y i : EReal)) :=
    fun i ↦ (EReal.continuous_coe_iff.mpr continuous_id |>.tendsto (y i)).comp
      ((coordCLM m i).continuous.tendsto y |>.comp hy)
  obtain ⟨ε, hε, φ, hcd, hsa, hφA, hφnorm, hφy⟩ :=
    curve_selection_at_infinity hA hf hxA hnorm hy_ereal
  refine ⟨ε, hε, φ, hcd, hsa, hφA, hφnorm, ((toLpHomeomorph m).continuous.tendsto y.ofLp).comp ?_⟩
  refine tendsto_pi_nhds.mpr fun i ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  have hmem : Set.Ioo ((y i - η : ℝ) : EReal) ((y i + η : ℝ) : EReal) ∈ 𝓝 (y i : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)) (EReal.coe_lt_coe_iff.mpr (by linarith))
  filter_upwards [(hφy i).eventually hmem] with t ht
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [EReal.coe_lt_coe_iff.mp ht.1], by linarith [EReal.coe_lt_coe_iff.mp ht.2]⟩

end CurveSelection

/-! ### 7. Growth Dichotomy Lemma and Puiseux Derivative Asymptotics -/

section GrowthDichotomy
private lemma tendsto_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc0 : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
    (continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using hc0.tendsto.mono_left nhdsWithin_le_nhds
/-- Equivalence of $f(t) = c t^\alpha + o(t^\alpha)$ and $f(t) / t^\alpha \to c$ as $t \to 0^+$. -/
theorem isLittleO_sub_rpow_iff_tendsto_div {f : ℝ → ℝ} {c α : ℝ} :
    ((fun t ↦ f t - c * t ^ α) =o[𝓝[>] 0] fun t ↦ t ^ α) ↔
      Tendsto (fun t ↦ f t / t ^ α) (𝓝[>] 0) (𝓝 c) := by
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
    exact absurd h0 (Real.rpow_pos_of_pos ht α).ne')]
  have hfun : (fun t ↦ (f t - c * t ^ α) / t ^ α) =ᶠ[𝓝[>] 0] fun t ↦ f t / t ^ α - c := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht α).ne']
  rw [tendsto_congr' hfun]
  exact ⟨fun h ↦ by simpa using h.add (tendsto_const_nhds (x := c)),
    fun h ↦ by simpa using h.sub (tendsto_const_nhds (x := c))⟩
/-- **Growth Dichotomy Lemma**: if $f \colon (0, \epsilon) \to \mathbb{R}$ is unary semi-algebraic
and nonvanishing on $(0, \epsilon)$, $f(t) = c t^q + o(t^q)$ ($c \ne 0$, $q \in \mathbb{Q}$). -/
theorem growth_dichotomy_lemma {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f (Set.Ioo 0 ε)) (hne : ∀ t ∈ Set.Ioo 0 ε, f t ≠ 0) :
    ∃ (c : ℝ) (q : ℚ), c ≠ 0 ∧
      ((fun t ↦ f t - c * t ^ (q : ℝ)) =o[𝓝[>] 0] fun t ↦ t ^ (q : ℝ)) ∧
      Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  have hf0 : ¬ f =ᶠ[𝓝[>] 0] 0 := fun h0 ↦ by
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨t, htI, ht0⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Ioo_mem_nhdsGT hε) h0)
    exact hne t htI ht0
  have hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨c, hc, htend⟩ := TauCeti.semialgebraicOrderRight_spec hf hD hf0
  exact ⟨c, TauCeti.semialgebraicOrderRight hf hD hf0, hc,
    isLittleO_sub_rpow_iff_tendsto_div.mpr htend, htend⟩

/-- If $f(t) / t^q \to c \ne 0$ as $t \to 0^+$ and $f$ is bounded near $0^+$, then $0 \le q$. -/
theorem nonneg_of_bounded_of_tendsto_div_rpow {f : ℝ → ℝ} {c : ℝ} {q : ℚ} (hc : c ≠ 0)
    (htend : Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c))
    {M : ℝ} (hbdd : ∀ᶠ t in 𝓝[>] 0, |f t| ≤ M) : 0 ≤ q := by
  by_contra hlt; push Not at hlt
  have hq_neg : (q : ℝ) < 0 := by exact_mod_cast hlt
  have hM0 : Tendsto (fun t : ℝ ↦ M * t ^ (-(q : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (neg_pos.mpr hq_neg))
  have hle : ∀ᶠ t in 𝓝[>] 0, |f t / t ^ (q : ℝ)| ≤ M * t ^ (-(q : ℝ)) := by
    filter_upwards [hbdd, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _), Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ht (Real.rpow_pos_of_pos ht0 _).le
  exact (abs_pos.mpr hc).not_ge (le_of_tendsto_of_tendsto htend.abs hM0 hle)

/-- If $f(t) / t^q \to c \ne 0$ and $f(t) \to 0$ as $t \to 0^+$, then $0 < q$. -/
theorem pos_of_tendsto_zero_of_tendsto_div_rpow {f : ℝ → ℝ} {c : ℝ} {q : ℚ} (hc : c ≠ 0)
    (htend : Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c))
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) : 0 < q := by
  have habs : Tendsto (fun t ↦ |f t|) (𝓝[>] 0) (𝓝 0) := by simpa using hf0.abs
  have h0_le : 0 ≤ q := nonneg_of_bounded_of_tendsto_div_rpow hc htend (M := 1)
    (by filter_upwards [habs.eventually (Iio_mem_nhds one_pos)] with t ht; exact ht.le)
  refine lt_of_le_of_ne h0_le fun hq0 ↦ hc ?_; subst hq0
  have heq : (fun t : ℝ ↦ f t / t ^ ((0 : ℚ) : ℝ)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with t _; simp
  exact tendsto_nhds_unique (htend.congr' heq) hf0

/-- If $f(t) / t^q \to c \ne 0$ and $|f(t)| \to +\infty$ as $t \to 0^+$, then $q < 0$. -/
theorem neg_of_tendsto_atTop_of_tendsto_div_rpow {f : ℝ → ℝ} {c : ℝ} {q : ℚ} (hc : c ≠ 0)
    (htend : Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c))
    (htop : Tendsto (fun t ↦ |f t|) (𝓝[>] 0) atTop) : q < 0 := by
  by_contra hge; push Not at hge
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hge
  have hsmall : ∀ᶠ t in 𝓝[>] 0, |f t| ≤ |c| + 1 := by
    filter_upwards [htend.abs.eventually (Iio_mem_nhds (lt_add_one |c|)),
      Ioo_mem_nhdsGT one_pos] with t ht htI
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos htI.1 _),
      div_lt_iff₀ (Real.rpow_pos_of_pos htI.1 _)] at ht
    exact ht.le.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one htI.1.le htI.2.le hq0))
  obtain ⟨t, ht1, ht2⟩ := (hsmall.and (htop.eventually (eventually_gt_atTop (|c| + 1)))).exists
  linarith

private lemma tendsto_mul_deriv_div_rpow_zero {ε : ℝ} (hε : 0 < ε) {r : ℝ → ℝ}
    (hr_sa : TauCeti.IsUnarySemialgebraicOn r (Set.Ioo 0 ε)) {q : ℚ}
    (hr_tend : Tendsto (fun t ↦ r t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t ↦ t * deriv r t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hr0 : r =ᶠ[𝓝[>] 0] 0
  · obtain ⟨δ₀, hδ₀, hsub₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
    have hev : r =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hsub₀
    have hd0 : deriv r t = 0 := by simpa using hev.deriv_eq
    simp [hd0]
  · have hD : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 ε := Ioo_mem_nhdsGT hε
    let qr : ℚ := TauCeti.semialgebraicOrderRight hr_sa hD hr0
    obtain ⟨cr, hcr, hcr_tend⟩ := TauCeti.semialgebraicOrderRight_spec hr_sa hD hr0
    have hr_abs : Tendsto (fun t ↦ |r t / t ^ (q : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr_tend.abs
    have hrbdd_q : ∀ᶠ t : ℝ in 𝓝[>] 0, |r t| ≤ 1 * t ^ (q : ℝ) := by
      filter_upwards [hr_abs.eventually (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        div_lt_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht; linarith
    have hq_lt : (q : ℝ) < (qr : ℝ) := lt_of_le_of_ne
      (TauCeti.le_semialgebraicOrderRight_of_rpow_bound hr_sa hD hr0 hrbdd_q) fun heq ↦ by
        have hqr_eq : qr = q := Rat.cast_injective heq.symm
        have hr_tend' : Tendsto (fun t ↦ r t / t ^ (qr : ℝ)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [hqr_eq] using hr_tend
        exact hcr (tendsto_nhds_unique hcr_tend hr_tend')
    obtain ⟨δ₁, hδ₁, hr_nash⟩ := hr_sa.exists_nash_eventually hD
    have hrbdd_qr : ∀ᶠ t : ℝ in 𝓝[>] 0, |r t| ≤ (|cr| + 1) * t ^ (qr : ℝ) := by
      filter_upwards [hcr_tend.abs.eventually (Iio_mem_nhds (lt_add_one |cr|)),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
        div_lt_iff₀ (Real.rpow_pos_of_pos ht0 _)] at ht; exact ht.le
    obtain ⟨δ₂, hδ₂, hiter⟩ := hr_nash.iteratedDeriv_bound_of_rpow_bound hδ₁ hrbdd_qr
    obtain ⟨C₁, _, hC₁⟩ := hiter 1
    have hpow0 : Tendsto (fun t : ℝ ↦ C₁ * t ^ ((qr : ℝ) - (q : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hq_lt))
    have habs0 : Tendsto (fun t : ℝ ↦ |t * deriv r t / t ^ (q : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hpow0
      filter_upwards [Ioo_mem_nhdsGT hδ₂.1] with t ht
      have hd1 := hC₁ t ht; rw [iteratedDeriv_one, Nat.cast_one] at hd1
      rw [abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos (Real.rpow_pos_of_pos ht.1 _),
        div_le_iff₀ (Real.rpow_pos_of_pos ht.1 _)]
      calc t * |deriv r t| ≤ t * (C₁ * t ^ ((qr : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hd1 ht.1.le
        _ = C₁ * (t ^ (1 : ℝ) * t ^ ((qr : ℝ) - 1)) := by rw [Real.rpow_one]; ring
        _ = C₁ * t ^ (qr : ℝ) := by rw [← Real.rpow_add ht.1]; ring_nf
        _ = C₁ * t ^ ((qr : ℝ) - (q : ℝ)) * t ^ (q : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add ht.1, sub_add_cancel]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)

/-- **Puiseux Derivative Asymptotic Law**: if $f \colon (0, \epsilon) \to \mathbb{R}$ is unary
semi-algebraic on $(0, \epsilon)$ and $f(t) / t^q \to c$ as $t \to 0^+$ (for any $c \in \mathbb{R}$
and $q \in \mathbb{Q}$), then $t f'(t) / t^q \to c q$ as $t \to 0^+$. -/
theorem tendsto_mul_deriv_div_rpow {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f (Set.Ioo 0 ε)) {c : ℝ} {q : ℚ}
    (htend : Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t ↦ t * deriv f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 (c * (q : ℝ))) := by
  have hI_sa : TauCeti.IsSemialgebraic {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo 0 ε} :=
    TauCeti.isSemialgebraic_fin1_of_isOpenIntervalOrRay (.Ioo 0 ε)
  let r : ℝ → ℝ := fun t ↦ f t - c * t ^ (q : ℝ)
  have hr_sa : TauCeti.IsUnarySemialgebraicOn r (Set.Ioo 0 ε) :=
    hf.sub ((TauCeti.isUnarySemialgebraicOn_rpow_rat hI_sa fun _ ht ↦ ht.1).smul c)
  have hr_tend : Tendsto (fun t ↦ r t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hsub : Tendsto (fun t ↦ f t / t ^ (q : ℝ) - c) (𝓝[>] 0) (𝓝 0) := by
      simpa using htend.sub (tendsto_const_nhds (x := c))
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [r]; rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht (q : ℝ)).ne']
  have hr_deriv := tendsto_mul_deriv_div_rpow_zero hε hr_sa hr_tend
  obtain ⟨δf, hδf, hf_nash⟩ := hf.exists_nash_eventually (Ioo_mem_nhdsGT hε)
  have hsum : Tendsto (fun t ↦ t * deriv r t / t ^ (q : ℝ) + c * (q : ℝ))
      (𝓝[>] 0) (𝓝 (c * (q : ℝ))) := by
    simpa using hr_deriv.add (tendsto_const_nhds (x := c * (q : ℝ)))
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε hδf)] with t ht
  have hdf : DifferentiableAt ℝ f t :=
    (hf_nash.differentiableOn t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
  have hdrpow : HasDerivAt (fun s : ℝ ↦ c * s ^ (q : ℝ)) (c * ((q : ℝ) * t ^ ((q : ℝ) - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul c
  have hdr : deriv r t = deriv f t - c * ((q : ℝ) * t ^ ((q : ℝ) - 1)) :=
    (hdf.hasDerivAt.sub hdrpow).deriv
  have htpow : t * t ^ ((q : ℝ) - 1) = t ^ (q : ℝ) := by
    nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht.1]; ring_nf
  have hnum : t * (deriv f t - c * ((q : ℝ) * t ^ ((q : ℝ) - 1))) =
      t * deriv f t - c * (q : ℝ) * t ^ (q : ℝ) := by
    calc t * (deriv f t - c * ((q : ℝ) * t ^ ((q : ℝ) - 1)))
        = t * deriv f t - c * (q : ℝ) * (t * t ^ ((q : ℝ) - 1)) := by ring
      _ = t * deriv f t - c * (q : ℝ) * t ^ (q : ℝ) := by rw [htpow]
  rw [hdr, hnum, sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht.1 (q : ℝ)).ne',
    sub_add_cancel]

/-- Logarithmic derivative asymptotic law at $0^+$: if $f$ is unary semi-algebraic on
$(0, \epsilon)$ and $f(t) / t^q \to c \ne 0$ as $t \to 0^+$, then $t f'(t) / f(t) \to q$. -/
theorem tendsto_mul_deriv_div_self {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f (Set.Ioo 0 ε)) {c : ℝ} {q : ℚ} (hc : c ≠ 0)
    (htend : Tendsto (fun t ↦ f t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t ↦ t * deriv f t / f t) (𝓝[>] 0) (𝓝 (q : ℝ)) := by
  have hquot := (tendsto_mul_deriv_div_rpow hε hf htend).div htend hc
  rw [mul_div_cancel_left₀ _ hc] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos ht (q : ℝ)).ne' (t * deriv f t) (f t)

end GrowthDichotomy

/-! ### 8. Monotonicity Lemma -/

section Monotonicity

private lemma isOpen_of_isOpenIntervalOrRay {I : Set ℝ} (hI : I.IsOpenIntervalOrRay) :
    IsOpen I := by
  rcases hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [isOpen_empty, isOpen_univ, isOpen_Iio, isOpen_Ioi, isOpen_Ioo]

private lemma exists_mem_and_subset_of_Ioo_subset_sUnion {u v : ℝ} (huv : u < v)
    {ℐ : Set (Set ℝ)} (hℐ_disj : ℐ.PairwiseDisjoint id)
    (hℐ_open : ∀ J ∈ ℐ, J.IsOpenIntervalOrRay) (hcov : Set.Ioo u v ⊆ ⋃₀ ℐ) :
    ∃ J ∈ ℐ, Set.Ioo u v ⊆ J := by
  let x₀ : ℝ := (u + v) / 2
  have hx₀ : x₀ ∈ Set.Ioo u v := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨J, hJ, hx₀J⟩ := hcov hx₀
  refine ⟨J, hJ, fun z hz ↦ by_contra fun hznotJ ↦ ?_⟩
  let Urest : Set ℝ := ⋃₀ (ℐ \ {J})
  have h_union : Set.Ioo u v ⊆ J ∪ Urest := fun w hw ↦ by
    obtain ⟨K, hK, hwK⟩ := hcov hw
    exact if hKJ : K = J then Or.inl (hKJ ▸ hwK) else Or.inr ⟨K, ⟨hK, hKJ⟩, hwK⟩
  obtain ⟨w, _, hwJ, ⟨K, ⟨hK, hKJ⟩, hwK⟩⟩ := isPreconnected_Ioo J Urest
    (isOpen_of_isOpenIntervalOrRay (hℐ_open J hJ))
    (isOpen_sUnion fun K hK ↦ isOpen_of_isOpenIntervalOrRay (hℐ_open K hK.1))
    h_union ⟨x₀, hx₀, hx₀J⟩ ⟨z, hz, (h_union hz).resolve_left hznotJ⟩
  exact disjoint_left.mp (hℐ_disj hJ hK (Ne.symm hKJ)) hwJ hwK

/-- **Monotonicity Lemma**: for $a < b$ in $\mathbb{R}$ and any semi-algebraic function
$f \colon [a, b] \to \mathbb{R}$, there exists a finite partition $a = t_0 < t_1 < \dots < t_{k+1}
= b$ such that on every open subinterval $(t_l, t_{l+1})$, $f$ is $C^1$ and either constant,
strictly increasing, or strictly decreasing. -/
theorem monotonicity_lemma {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f (Set.Icc a b)) :
    ∃ (k : ℕ) (t : Fin (k + 2) → ℝ),
      StrictMono t ∧ t 0 = a ∧ t (Fin.last (k + 1)) = b ∧
      ∀ l : Fin (k + 1),
        ContDiffOn ℝ 1 f (Set.Ioo (t l.castSucc) (t l.succ)) ∧
        ((∀ x ∈ Set.Ioo (t l.castSucc) (t l.succ),
            ∀ y ∈ Set.Ioo (t l.castSucc) (t l.succ), f x = f y) ∨
          StrictMonoOn f (Set.Ioo (t l.castSucc) (t l.succ)) ∨
          StrictAntiOn f (Set.Ioo (t l.castSucc) (t l.succ))) := by
  classical
  have hf_fin1 : TauCeti.IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo a b} :=
    (TauCeti.isSemialgebraicOn_comp_equiv_iff (Equiv.equivPUnit (Fin 1)).symm).mp
      (hf.mono_of_isOpenIntervalOrRay (.Ioo a b) Set.Ioo_subset_Icc_self)
  obtain ⟨P, ℐ, hP_fin, hP_sub, _, hℐ_disj, hℐ_open, _, hcov, hreg⟩ :=
    hf_fin1.exists_unary_nash_monotonicity_decomposition
  let F : Finset ℝ := hP_fin.toFinset
  have haF : a ∉ F := fun h ↦ (hP_sub (hP_fin.mem_toFinset.mp h)).1.false
  have hbF : b ∉ F := fun h ↦ (hP_sub (hP_fin.mem_toFinset.mp h)).2.false
  let S : Finset ℝ := insert a (insert b F)
  have hcard : S.card = F.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, haF]), Finset.card_insert_of_notMem hbF]
  let e : Fin (F.card + 2) ≃o S := S.orderIsoOfFin hcard
  let t : Fin (F.card + 2) → ℝ := fun i ↦ (e i).1
  have ht_mono : StrictMono t := fun _ _ hij ↦ e.strictMono hij
  have hS_bounds : ∀ x ∈ S, a ≤ x ∧ x ≤ b := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨le_rfl, hab.le⟩
    · rcases Finset.mem_insert.mp hx' with rfl | hxF
      · exact ⟨hab.le, le_rfl⟩
      · exact ⟨(hP_sub (hP_fin.mem_toFinset.mp hxF)).1.le,
          (hP_sub (hP_fin.mem_toFinset.mp hxF)).2.le⟩
  have haS : a ∈ S := Finset.mem_insert_self a _
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b F)
  have ht0 : t 0 = a := le_antisymm
    (Subtype.mk_le_mk.mp ((e.le_iff_le.mpr (Fin.zero_le (e.symm ⟨a, haS⟩))).trans_eq
      (e.apply_symm_apply ⟨a, haS⟩))) (hS_bounds (t 0) (e 0).2).1
  have htlast : t (Fin.last (F.card + 1)) = b := le_antisymm (hS_bounds (t _) (e _).2).2
    (Subtype.mk_le_mk.mp ((e.apply_symm_apply ⟨b, hbS⟩).symm.trans_le
      (e.le_iff_le.mpr (Fin.le_last (e.symm ⟨b, hbS⟩)))))
  refine ⟨F.card, t, ht_mono, ht0, htlast, fun l ↦ ?_⟩
  let Il := Set.Ioo (t l.castSucc) (t l.succ)
  have hIl_sub_Ioo : Il ⊆ Set.Ioo a b := fun x hx ↦
    ⟨(ht0 ▸ ht_mono.monotone (Fin.zero_le l.castSucc)).trans_lt hx.1,
      hx.2.trans_le (htlast ▸ ht_mono.monotone (Fin.le_last l.succ))⟩
  have hIl_notP : ∀ x ∈ Il, x ∉ P := fun x hx hxP ↦ by
    have hxS : x ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hP_fin.mem_toFinset.mpr hxP))
    let m : Fin (F.card + 2) := e.symm ⟨x, hxS⟩
    have htm : t m = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
    have h1 : (l : ℕ) < (m : ℕ) := ht_mono.lt_iff_lt.mp (htm ▸ hx.1)
    have h2 : (m : ℕ) < (l : ℕ) + 1 := ht_mono.lt_iff_lt.mp (htm ▸ hx.2)
    omega
  obtain ⟨J, hJ, hIl_sub_J⟩ := exists_mem_and_subset_of_Ioo_subset_sUnion
    (ht_mono Fin.castSucc_lt_succ) hℐ_disj (fun K hK ↦ (hℐ_open K hK).1)
    fun x hx ↦ (by rw [← hcov]; exact hIl_sub_Ioo hx : x ∈ P ∪ ⋃₀ ℐ).resolve_left (hIl_notP x hx)
  obtain ⟨_, han, _, _, hmon⟩ := hreg J hJ
  refine ⟨(han.mono hIl_sub_J).contDiffOn_of_completeSpace, ?_⟩
  rcases hmon with hconst | hinc | hdec
  · exact Or.inl fun x hx y hy ↦ hconst x (hIl_sub_J hx) y (hIl_sub_J hy)
  · exact Or.inr (Or.inl (hinc.mono hIl_sub_J))
  · exact Or.inr (Or.inr (hdec.mono hIl_sub_J))

/-- Right-hand germ specialization of the **Monotonicity Lemma** on $(0, \epsilon)$: every unary
semi-algebraic function on $(0, \epsilon)$ is Nash ($C^\infty$) and either constant, strictly
increasing, or strictly decreasing on $(0, \delta)$ for some $\delta \in (0, \epsilon]$. -/
theorem exists_Ioo_zero_const_or_strictMono_or_strictAnti {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : TauCeti.IsUnarySemialgebraicOn f (Set.Ioo 0 ε)) :
    ∃ δ ∈ Set.Ioc 0 ε,
      TauCeti.IsUnaryNashOn f (Set.Ioo 0 δ) ∧
      ((∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ, f x = f y) ∨
        StrictMonoOn f (Set.Ioo 0 δ) ∨
        StrictAntiOn f (Set.Ioo 0 δ)) := by
  have hf_fin1 : TauCeti.IsSemialgebraicOn (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ f (x 0))
      {x : Fin 1 → ℝ | x 0 ∈ Set.Ioo 0 ε} :=
    (TauCeti.isSemialgebraicOn_comp_equiv_iff (Equiv.equivPUnit (Fin 1)).symm).mp hf
  obtain ⟨P, ℐ, hP_fin, hP_sub, _, hℐ_disj, hℐ_open, _, hcov, hreg⟩ :=
    hf_fin1.exists_unary_nash_monotonicity_decomposition
  have hδP : ∃ δ > 0, δ ≤ ε ∧ ∀ t ∈ Set.Ioo 0 δ, t ∉ P := by
    by_cases hne : P.Nonempty
    · let δ₀ := hP_fin.toFinset.min' (by simpa)
      have hmem : δ₀ ∈ P := hP_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      refine ⟨δ₀, (hP_sub hmem).1, (hP_sub hmem).2.le, fun t ht htP ↦ ?_⟩
      exact not_lt_of_ge (Finset.min'_le _ t (hP_fin.mem_toFinset.mpr htP)) ht.2
    · exact ⟨ε, hε, le_rfl, fun t _ htP ↦ hne ⟨t, htP⟩⟩
  obtain ⟨δ, hδ_pos, hδε, hnotP⟩ := hδP
  obtain ⟨J, hJ, hsubJ⟩ := exists_mem_and_subset_of_Ioo_subset_sUnion hδ_pos hℐ_disj
    (fun K hK ↦ (hℐ_open K hK).1) fun t ht ↦
      (by rw [← hcov]; exact ⟨ht.1, ht.2.trans_le hδε⟩ : t ∈ P ∪ ⋃₀ ℐ).resolve_left (hnotP t ht)
  obtain ⟨hnash, _, _, _, hmon⟩ := hreg J hJ
  have hIoo_sa : TauCeti.IsSemialgebraic {u : Fin 1 → ℝ | u 0 ∈ Set.Ioo 0 δ} :=
    TauCeti.isSemialgebraic_fin1_of_isOpenIntervalOrRay (.Ioo 0 δ)
  refine ⟨δ, ⟨hδ_pos, hδε⟩,
    (TauCeti.isUnaryNashOn_iff_forall_isNashAt isOpen_Ioo hIoo_sa).mpr
      fun t ht ↦ hnash t (hsubJ ht), ?_⟩
  rcases hmon with hconst | hinc | hdec
  · exact Or.inl fun x hx y hy ↦ hconst x (hsubJ hx) y (hsubJ hy)
  · exact Or.inr (Or.inl (hinc.mono hsubJ))
  · exact Or.inr (Or.inr (hdec.mono hsubJ))

end Monotonicity

end Papers.arxiv_1611_07108
