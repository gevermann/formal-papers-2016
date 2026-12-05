module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Makarychev, Yury Makarychev, "A
   Union of Euclidean Metric Spaces is Euclidean", arXiv:1602.08426,
   https://arxiv.org/abs/1602.08426, DOI: https://doi.org/10.19086/da.876. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzExtension.LeeNaor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1602_08426.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_1602_08426.MainTheorem

/-!
# External Bi-Lipschitz Extensions and Arbitrary Normed Space Bounds

This module formalizes Section 4 of Konstantin Makarychev and Yury Makarychev, *"A Union of
Euclidean Metric Spaces is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis 2016:14), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1602_08426.example_no_continuous_injective_extension_real`: counterexample on
  $\{0, 1, 2\} \subset \mathbb{R}$ showing that ordinary bi-Lipschitz maps need not admit
  continuous injective extensions into the same ambient space.
* `Papers.arxiv_1602_08426.theorem_biLipschitz_extension`,
  `Papers.arxiv_1602_08426.theorem_biLipschitz_extension_ell2`: External Bi-Lipschitz Extension
  Theorem (Theorem 4.2) with explicit distortion $9 D + 2$.
* `Papers.arxiv_1602_08426.theorem_extension`,
  `Papers.arxiv_1602_08426.theorem_extension_of_one_le`,
  `Papers.arxiv_1602_08426.theorem_extension_nontrivial`: generalization of the main union
  theorem (Theorem 4.3) to arbitrary real normed spaces $U, V$ with distortion bound
  $7(E_A D_B + D_A E_B) + 3(D_A + D_B)$ (and $10(E_A D_B + D_A E_B)$ whenever $1 \le E_A, E_B$).
* `Papers.arxiv_1602_08426.corollary_naor`: Naor's corollary (Corollary 4.4) via the Lee–Naor
  finite-subset extension theorem.

## Source correspondence

* Section 4.1 (`makarychev2016.tex:651-657`) — `example_no_continuous_injective_extension_real`.
* Section 4.1, Theorem 4.2 (`makarychev2016.tex:668-715`) — `theorem_biLipschitz_extension`,
  `theorem_biLipschitz_extension_ell2`.
* Section 4.2, Theorem 4.3 (`makarychev2016.tex:728-738`) — `theorem_extension`,
  `theorem_extension_of_one_le`, `theorem_extension_nontrivial`.
* Section 4.2, Corollary 4.4 (`makarychev2016.tex:741-750`) — `corollary_naor`.
-/

open Filter Function Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1602_08426

public section

/-! ### Counterexample on $\mathbb{R}$ (`makarychev2016.tex:655-657`) -/

/-- Counterexample showing that even in dimension $1$, a bi-Lipschitz map on $\{0, 1, 2\}$
($0 \mapsto 0$, $1 \mapsto 2$, $2 \mapsto 1$, distortion $4$) admits no continuous injective
extension $\mathbb{R} \to \mathbb{R}$. -/
theorem example_no_continuous_injective_extension_real :
    let S : Set ℝ := {0, 1, 2}
    let f : S → S := fun x ↦
      if x.1 = 0 then ⟨0, by simp [S]⟩
      else if x.1 = 1 then ⟨2, by simp [S]⟩
      else ⟨1, by simp [S]⟩
    Metric.IsBiLipschitzDistortion 4 f ∧
    ¬ ∃ g : ℝ → ℝ, Continuous g ∧ Function.Injective g ∧ ∀ x : S, g x.1 = (f x).1 := by
  intro S f
  constructor
  · rw [Metric.isBiLipschitzDistortion_iff]
    refine ⟨1 / 2, by norm_num, fun x y ↦ ?_⟩
    have hx' := x.2
    have hy' := y.2
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx' hy'
    rcases hx' with hx | hx | hx <;> rcases hy' with hy | hy | hy <;>
      simp only [f, Subtype.dist_eq, Real.dist_eq, hx, hy] <;>
      split_ifs <;> (try linarith) <;> norm_num
  · rintro ⟨g, hg_cont, hg_inj, hg_ext⟩
    have hg0 : g 0 = 0 := by simpa [f] using hg_ext ⟨0, by simp [S]⟩
    have hg1 : g 1 = 2 := by simpa [f] using hg_ext ⟨1, by simp [S]⟩
    have hg2 : g 2 = 1 := by simpa [f] using hg_ext ⟨2, by simp [S]⟩
    have hivt := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg_cont.continuousOn
    rw [hg0, hg1] at hivt
    obtain ⟨t, ht, hgt⟩ := hivt (show (1 : ℝ) ∈ Set.Icc 0 2 by norm_num)
    have ht2 : t = 2 := hg_inj (hgt.trans hg2.symm)
    linarith [ht.2]

/-! ### External Bi-Lipschitz Extension Theorem (Theorem 4.2) -/

private noncomputable def gluedDist {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} (f₀ : A → V) : U ⊕ V → U ⊕ V → ℝ
  | .inl u₁, .inl u₂ => dist u₁ u₂
  | .inl u, .inr v => ⨅ x : A, dist u x.1 + dist (f₀ x) v
  | .inr v, .inl u => ⨅ x : A, dist u x.1 + dist (f₀ x) v
  | .inr v₁, .inr v₂ =>
      min (dist v₁ v₂)
        (⨅ p : A × A, dist v₁ (f₀ p.1) + dist p.1.1 p.2.1 + dist (f₀ p.2) v₂)

private lemma gluedDist_nonneg {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} [Nonempty A] (f₀ : A → V) (p q : U ⊕ V) : 0 ≤ gluedDist f₀ p q := by
  cases p <;> cases q
  · exact dist_nonneg
  · exact le_ciInf fun _ ↦ by positivity
  · exact le_ciInf fun _ ↦ by positivity
  · exact le_min dist_nonneg (le_ciInf fun _ ↦ by positivity)

private lemma gluedDist_self {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} (f₀ : A → V) (p : U ⊕ V) : gluedDist f₀ p p = 0 := by
  cases p with
  | inl u => exact dist_self u
  | inr v =>
    refine le_antisymm (min_le_of_left_le (dist_self v).le) ?_
    rcases isEmpty_or_nonempty A with hAe | hAne
    · have : IsEmpty (A × A) := Function.isEmpty Prod.fst
      simp [gluedDist]
    · exact le_min (dist_self v).symm.le (le_ciInf fun _ ↦ by positivity)

private lemma gluedDist_comm {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} (f₀ : A → V) (p q : U ⊕ V) : gluedDist f₀ p q = gluedDist f₀ q p := by
  cases p with
  | inl u => cases q <;> simp [gluedDist, dist_comm]
  | inr v =>
    cases q with
    | inl u => rfl
    | inr v' =>
      simp only [gluedDist, dist_comm v v']
      congr 1
      rcases isEmpty_or_nonempty A with hAe | hAne
      · have : IsEmpty (A × A) := Function.isEmpty Prod.fst
        simp
      · refine le_antisymm ?_ ?_ <;> refine le_ciInf fun ⟨a₁, a₂⟩ ↦ ?_
        · exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ (a₂, a₁)).trans_eq
            (by rw [dist_comm v (f₀ a₂), dist_comm a₂.1 a₁.1, dist_comm (f₀ a₁) v']; ring)
        · exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ (a₂, a₁)).trans_eq
            (by rw [dist_comm v' (f₀ a₂), dist_comm a₂.1 a₁.1, dist_comm (f₀ a₁) v]; ring)

private lemma gluedDist_glued {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} (f₀ : A → V) (x : A) :
    gluedDist f₀ (.inl x.1) (.inr (f₀ x)) = 0 := by
  have : Nonempty A := ⟨x⟩
  refine le_antisymm ?_ (gluedDist_nonneg f₀ _ _)
  exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ x).trans_eq (by simp)

private lemma gluedDist_triangle {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} [Nonempty A] {f₀ : A → V} (hnc : IsNonContracting f₀)
    (p q r : U ⊕ V) :
    gluedDist f₀ p r ≤ gluedDist f₀ p q + gluedDist f₀ q r := by
  have hnc' : ∀ a₁ a₂ : A, dist a₁.1 a₂.1 ≤ dist (f₀ a₁) (f₀ a₂) := fun a₁ a₂ ↦ by
    simpa [Subtype.dist_eq] using isNonContracting_iff.mp hnc a₁ a₂
  have bdd₁ : ∀ (u : U) (v : V),
      BddBelow (Set.range fun x : A ↦ dist u x.1 + dist (f₀ x) v) :=
    fun _ _ ↦ ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩
  have bdd₂ : ∀ (v₁ v₂ : V),
      BddBelow (Set.range fun z : A × A ↦ dist v₁ (f₀ z.1) + dist z.1.1 z.2.1 + dist (f₀ z.2) v₂) :=
    fun _ _ ↦ ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩
  have h_inl_inr_inl : ∀ u₁ : U, ∀ v : V, ∀ u₂ : U,
      dist u₁ u₂ ≤ gluedDist f₀ (.inl u₁) (.inr v) + gluedDist f₀ (.inr v) (.inl u₂) := by
    intro u₁ v u₂
    simp only [gluedDist]
    rw [← sub_le_iff_le_add']
    refine le_ciInf fun x₂ ↦ ?_
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun x₁ ↦ ?_
    rw [sub_le_iff_le_add]
    have htri := dist_triangle4 u₁ x₁.1 x₂.1 u₂
    have hV := dist_triangle (f₀ x₁) v (f₀ x₂)
    linarith only [htri, hV, hnc' x₁ x₂, dist_comm v (f₀ x₂), dist_comm x₂.1 u₂]
  have h_inl_inl_inr : ∀ u₁ u₂ : U, ∀ v : V,
      gluedDist f₀ (.inl u₁) (.inr v) ≤
        dist u₁ u₂ + gluedDist f₀ (.inl u₂) (.inr v) := by
    intro u₁ u₂ v
    simp only [gluedDist]
    rw [← sub_le_iff_le_add']
    refine le_ciInf fun x ↦ ?_
    rw [sub_le_iff_le_add']
    exact (ciInf_le (bdd₁ u₁ v) x).trans (by linarith only [dist_triangle u₁ u₂ x.1])
  have h_inl_inr_inr : ∀ u : U, ∀ v₁ v₂ : V,
      gluedDist f₀ (.inl u) (.inr v₂) ≤
        gluedDist f₀ (.inl u) (.inr v₁) + gluedDist f₀ (.inr v₁) (.inr v₂) := by
    intro u v₁ v₂
    simp only [gluedDist]
    rcases le_total (dist v₁ v₂)
        (⨅ z : A × A, dist v₁ (f₀ z.1) + dist z.1.1 z.2.1 + dist (f₀ z.2) v₂) with hmin | hmin
    · rw [min_eq_left hmin, ← sub_le_iff_le_add]
      refine le_ciInf fun x ↦ ?_
      rw [sub_le_iff_le_add]
      exact (ciInf_le (bdd₁ u v₂) x).trans (by linarith only [dist_triangle (f₀ x) v₁ v₂])
    · rw [min_eq_right hmin, ← sub_le_iff_le_add']
      refine le_ciInf fun ⟨a₁, a₂⟩ ↦ ?_
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun x ↦ ?_
      rw [sub_le_iff_le_add]
      have h1 : dist x.1 a₁.1 ≤ dist (f₀ x) (f₀ a₁) := hnc' x a₁
      have h2 : dist (f₀ x) (f₀ a₁) ≤ dist (f₀ x) v₁ + dist v₁ (f₀ a₁) := dist_triangle _ _ _
      have h3 : dist u a₂.1 ≤ dist u x.1 + dist x.1 a₁.1 + dist a₁.1 a₂.1 := by
        linarith only [dist_triangle u x.1 a₂.1, dist_triangle x.1 a₁.1 a₂.1]
      exact (ciInf_le (bdd₁ u v₂) a₂).trans (by linarith only [h1, h2, h3])
  have h_inr_inl_inr : ∀ v₁ : V, ∀ u : U, ∀ v₂ : V,
      gluedDist f₀ (.inr v₁) (.inr v₂) ≤
        gluedDist f₀ (.inr v₁) (.inl u) + gluedDist f₀ (.inl u) (.inr v₂) := by
    intro v₁ u v₂
    simp only [gluedDist]
    refine min_le_of_right_le ?_
    rw [← sub_le_iff_le_add']
    refine le_ciInf fun a₂ ↦ ?_
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    refine le_ciInf fun a₁ ↦ ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le (bdd₂ v₁ v₂) (a₁, a₂)).trans ?_
    linarith only [dist_triangle a₁.1 u a₂.1, dist_comm v₁ (f₀ a₁), dist_comm u a₁.1]
  have h_inr_inr_inr : ∀ v₁ v₂ v₃ : V,
      gluedDist f₀ (.inr v₁) (.inr v₃) ≤
        gluedDist f₀ (.inr v₁) (.inr v₂) + gluedDist f₀ (.inr v₂) (.inr v₃) := by
    intro v₁ v₂ v₃
    dsimp only [gluedDist]
    set I₁₂ := ⨅ z : A × A, dist v₁ (f₀ z.1) + dist z.1.1 z.2.1 + dist (f₀ z.2) v₂
    set I₂₃ := ⨅ z : A × A, dist v₂ (f₀ z.1) + dist z.1.1 z.2.1 + dist (f₀ z.2) v₃
    rcases le_total (dist v₁ v₂) I₁₂ with h12 | h12 <;>
      rcases le_total (dist v₂ v₃) I₂₃ with h23 | h23
    · rw [min_eq_left h12, min_eq_left h23]
      exact min_le_of_left_le (dist_triangle v₁ v₂ v₃)
    · rw [min_eq_left h12, min_eq_right h23]
      refine min_le_of_right_le ?_
      rw [← sub_le_iff_le_add']
      refine le_ciInf fun ⟨a₁, a₂⟩ ↦ ?_
      rw [sub_le_iff_le_add']
      exact (ciInf_le (bdd₂ v₁ v₃) (a₁, a₂)).trans (by linarith only [dist_triangle v₁ v₂ (f₀ a₁)])
    · rw [min_eq_right h12, min_eq_left h23]
      refine min_le_of_right_le ?_
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun ⟨a₁, a₂⟩ ↦ ?_
      rw [sub_le_iff_le_add]
      exact (ciInf_le (bdd₂ v₁ v₃) (a₁, a₂)).trans (by linarith only [dist_triangle (f₀ a₂) v₂ v₃])
    · rw [min_eq_right h12, min_eq_right h23]
      refine min_le_of_right_le ?_
      rw [← sub_le_iff_le_add']
      refine le_ciInf fun ⟨b₁, b₂⟩ ↦ ?_
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
      refine le_ciInf fun ⟨a₁, a₂⟩ ↦ ?_
      rw [sub_le_iff_le_add]
      have htri : dist a₁.1 b₂.1 ≤ dist a₁.1 a₂.1 + dist (f₀ a₂) v₂ + dist v₂ (f₀ b₁) +
          dist b₁.1 b₂.1 := by
        have h1 : dist a₂.1 b₁.1 ≤ dist (f₀ a₂) (f₀ b₁) := hnc' a₂ b₁
        have h2 : dist (f₀ a₂) (f₀ b₁) ≤ dist (f₀ a₂) v₂ + dist v₂ (f₀ b₁) := dist_triangle _ _ _
        have h3 : dist a₁.1 b₂.1 ≤ dist a₁.1 a₂.1 + dist a₂.1 b₁.1 + dist b₁.1 b₂.1 := by
          linarith only [dist_triangle a₁.1 a₂.1 b₂.1, dist_triangle a₂.1 b₁.1 b₂.1]
        linarith only [h1, h2, h3]
      exact (ciInf_le (bdd₂ v₁ v₃) (a₁, b₂)).trans (by linarith only [htri])
  rcases p with u₁ | v₁ <;> rcases q with u₂ | v₂ <;> rcases r with u₃ | v₃
  · exact dist_triangle u₁ u₂ u₃
  · exact h_inl_inl_inr u₁ u₂ v₃
  · exact h_inl_inr_inl u₁ v₂ u₃
  · exact h_inl_inr_inr u₁ v₂ v₃
  · rw [gluedDist_comm f₀ (.inr v₁) (.inl u₃), gluedDist_comm f₀ (.inr v₁) (.inl u₂),
      gluedDist_comm f₀ (.inl u₂) (.inl u₃), add_comm]
    exact h_inl_inl_inr u₃ u₂ v₁
  · exact h_inr_inl_inr v₁ u₂ v₃
  · rw [gluedDist_comm f₀ (.inr v₁) (.inr v₂), gluedDist_comm f₀ (.inr v₂) (.inl u₃),
      gluedDist_comm f₀ (.inr v₁) (.inl u₃), add_comm]
    exact h_inl_inr_inr u₃ v₂ v₁
  · exact h_inr_inr_inr v₁ v₂ v₃

@[instance_reducible]
private noncomputable def gluedPseudoMetricSpace {U V : Type*} [MetricSpace U] [MetricSpace V]
    {A : Set U} [Nonempty A] {f₀ : A → V} (hnc : IsNonContracting f₀) :
    PseudoMetricSpace (U ⊕ V) where
  dist := gluedDist f₀
  dist_self := gluedDist_self f₀
  dist_comm := gluedDist_comm f₀
  dist_triangle := gluedDist_triangle hnc

/-- External bi-Lipschitz extension theorem (Theorem 4.2): for subspaces
$A \subseteq \ell_2^a$ and $B \subseteq \ell_2^b$, any bi-Lipschitz map $f : A \to B$ of
distortion $D \ge 0$ admits an external extension $(f_1, f_2)$ into $\ell_2^{a+b+1}$ with
distortion at most $9 D + 2$. -/
theorem theorem_biLipschitz_extension {a b : ℕ∞} {A : Set (L2Space a)} {B : Set (L2Space b)}
    {f : A → B} {D : ℝ} (hD : 0 ≤ D) (hf : Metric.IsBiLipschitzDistortion D f) :
    ∃ (f₁ : L2Space a → L2Space (a + b + 1)) (f₂ : L2Space b → L2Space (a + b + 1)),
      IsExternalExtension A (fun x ↦ (f x).1) (9 * D + 2) f₁ f₂ := by
  classical
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · rcases isEmpty_or_nonempty A with hAemp | hAne
    · let f₁ : L2Space a → L2Space (a + b + 1) := fun u ↦
        l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u, 0), 0))
      let f₂ : L2Space b → L2Space (a + b + 1) := fun v ↦
        l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (0, v), 0))
      have hf₁ : Isometry f₁ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsub :
            WithLp.toLp 2 (WithLp.toLp 2 (u₁, (0 : L2Space b)), (0 : ℝ)) -
              WithLp.toLp 2 (WithLp.toLp 2 (u₂, (0 : L2Space b)), (0 : ℝ)) =
              WithLp.toLp 2 (WithLp.toLp 2 (u₁ - u₂, (0 : L2Space b)), (0 : ℝ)) := by
          change WithLp.toLp 2 (WithLp.toLp 2 (u₁ - u₂, (0 : L2Space b) - 0), (0 : ℝ) - 0) = _
          rw [sub_self, sub_self]
        simp only [f₁, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp
      have hf₂ : Isometry f₂ := Isometry.of_dist_eq fun v₁ v₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsub :
            WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₁), (0 : ℝ)) -
              WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₂), (0 : ℝ)) =
              WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₁ - v₂), (0 : ℝ)) := by
          change WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a) - 0, v₁ - v₂), (0 : ℝ) - 0) = _
          rw [sub_self, sub_self]
        simp only [f₂, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact ⟨f₁, f₂, isExternalExtension_iff.mpr
        ⟨hf₁.isBiLipschitzDistortion.mono (by linarith only [hD]),
         hf₂.isBiLipschitzDistortion.mono (by linarith only [hD]),
         fun x ↦ isEmptyElim x⟩⟩
    · obtain ⟨x₀⟩ := hAne
      let f₁ : L2Space a → L2Space (a + b + 1) := fun u ↦
        l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u - x₀.1, 0), 0))
      let f₂ : L2Space b → L2Space (a + b + 1) := fun v ↦
        l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (0, v - (f x₀).1), 0))
      have hf₁ : Isometry f₁ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsub :
            WithLp.toLp 2 (WithLp.toLp 2 (u₁ - x₀.1, (0 : L2Space b)), (0 : ℝ)) -
              WithLp.toLp 2 (WithLp.toLp 2 (u₂ - x₀.1, (0 : L2Space b)), (0 : ℝ)) =
              WithLp.toLp 2 (WithLp.toLp 2 (u₁ - u₂, (0 : L2Space b)), (0 : ℝ)) := by
          change WithLp.toLp 2 (WithLp.toLp 2 ((u₁ - x₀.1) - (u₂ - x₀.1),
            (0 : L2Space b) - 0), (0 : ℝ) - 0) = _
          rw [sub_sub_sub_cancel_right, sub_self, sub_self]
        simp only [f₁, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp
      have hf₂ : Isometry f₂ := Isometry.of_dist_eq fun v₁ v₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        have hsub :
            WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₁ - (f x₀).1), (0 : ℝ)) -
              WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₂ - (f x₀).1), (0 : ℝ)) =
              WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a), v₁ - v₂), (0 : ℝ)) := by
          change WithLp.toLp 2 (WithLp.toLp 2 ((0 : L2Space a) - 0,
            (v₁ - (f x₀).1) - (v₂ - (f x₀).1)), (0 : ℝ) - 0) = _
          rw [sub_sub_sub_cancel_right, sub_self, sub_self]
        simp only [f₂, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp
      refine ⟨f₁, f₂, isExternalExtension_iff.mpr
        ⟨hf₁.isBiLipschitzDistortion.mono (by linarith only [hD]),
         hf₂.isBiLipschitzDistortion.mono (by linarith only [hD]),
         fun x ↦ ?_⟩⟩
      rw [Subsingleton.elim x x₀]
      simp [f₁, f₂]
  · have : Nonempty A := @Nontrivial.to_nonempty A hnt
    have hD1 : 1 ≤ D := hf.one_le
    obtain ⟨c, hc_pos, hdist⟩ := (Metric.isBiLipschitzDistortion_iff).mp hf
    let f₀ : A → L2Space b := fun x ↦ c⁻¹ • (f x).1
    have hnc₀ : IsNonContracting f₀ := by
      rw [isNonContracting_iff]
      intro x y
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hlo := (hdist x y).1
      rw [Subtype.dist_eq] at hlo
      rw [Subtype.dist_eq]
      calc dist x.1 y.1 = c⁻¹ * (c * dist x.1 y.1) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ c⁻¹ * dist (f x).1 (f y).1 := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_pos.le)
    have hlip₀ : ∀ x y : A, dist (f₀ x) (f₀ y) ≤ D * dist x y := fun x y ↦ by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      have hhi := (hdist x y).2
      rw [Subtype.dist_eq] at hhi
      calc c⁻¹ * dist (f x).1 (f y).1 ≤ c⁻¹ * (D * c * dist x y) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hc_pos.le)
        _ = D * dist x y := by field_simp [hc_pos.ne']
    let pm : PseudoMetricSpace (L2Space a ⊕ L2Space b) := gluedPseudoMetricSpace hnc₀
    let _ : PseudoMetricSpace (L2Space a ⊕ L2Space b) := pm
    let _ : TopologicalSpace (L2Space a ⊕ L2Space b) := pm.toUniformSpace.toTopologicalSpace
    let X : Type _ := SeparationQuotient (L2Space a ⊕ L2Space b)
    let mkU : L2Space a → X := fun u ↦ SeparationQuotient.mk (.inl u)
    let mkV : L2Space b → X := fun v ↦ SeparationQuotient.mk (.inr v)
    have hmkU_dist : ∀ u₁ u₂ : L2Space a, dist (mkU u₁) (mkU u₂) = dist u₁ u₂ := fun _ _ ↦ rfl
    have hmkU_inj : Function.Injective mkU := fun u₁ u₂ h ↦ by
      have hd : dist u₁ u₂ = 0 := by rw [← hmkU_dist, h, dist_self]
      exact dist_eq_zero.mp hd
    have hmkV_le : ∀ v₁ v₂ : L2Space b, dist (mkV v₁) (mkV v₂) ≤ dist v₁ v₂ := fun v₁ v₂ ↦
      min_le_left _ _
    have hmkV_ge : ∀ v₁ v₂ : L2Space b, dist v₁ v₂ ≤ D * dist (mkV v₁) (mkV v₂) := fun v₁ v₂ ↦ by
      change dist v₁ v₂ ≤ D * gluedDist f₀ (.inr v₁) (.inr v₂)
      dsimp only [gluedDist]
      rcases le_total (dist v₁ v₂)
          (⨅ p : A × A, dist v₁ (f₀ p.1) + dist p.1.1 p.2.1 + dist (f₀ p.2) v₂) with hmin | hmin
      · rw [min_eq_left hmin]
        exact le_mul_of_one_le_left dist_nonneg hD1
      · rw [min_eq_right hmin, mul_comm D]
        rw [← div_le_iff₀ (by linarith only [hD1] : 0 < D)]
        refine le_ciInf fun ⟨x, y⟩ ↦ ?_
        have hxy : dist (f₀ x) (f₀ y) ≤ D * dist x.1 y.1 := hlip₀ x y
        have hdiv : dist (f₀ x) (f₀ y) / D ≤ dist x.1 y.1 :=
          (div_le_iff₀ (by linarith only [hD1] : 0 < D)).mpr (by linarith only [hxy])
        have htri := dist_triangle4 v₁ (f₀ x) (f₀ y) v₂
        have h1 : dist v₁ v₂ / D ≤ dist v₁ (f₀ x) + dist (f₀ x) (f₀ y) / D + dist (f₀ y) v₂ := by
          have := (div_le_div_of_nonneg_right htri (by linarith only [hD1] : 0 ≤ D))
          have hdv1 : dist v₁ (f₀ x) / D ≤ dist v₁ (f₀ x) := div_le_self dist_nonneg hD1
          have hdv2 : dist (f₀ y) v₂ / D ≤ dist (f₀ y) v₂ := div_le_self dist_nonneg hD1
          linarith only [this, hdv1, hdv2,
            add_div (dist v₁ (f₀ x) + dist (f₀ x) (f₀ y)) (dist (f₀ y) v₂) D,
            add_div (dist v₁ (f₀ x)) (dist (f₀ x) (f₀ y)) D]
        linarith only [hdiv, h1]
    have hmkV_inj : Function.Injective mkV := fun v₁ v₂ h ↦ by
      have hd : dist v₁ v₂ ≤ 0 := by
        simpa [h, dist_self] using hmkV_ge v₁ v₂
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    have hcomm : ∀ x : A, mkU x.1 = mkV (f₀ x) := fun x ↦
      SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr (gluedDist_glued f₀ x))
    let A_X : Set X := Set.range mkU
    let B_X : Set X := Set.range mkV
    have hAB_X : A_X ∪ B_X = Set.univ := by
      ext q
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk q
      rcases p with u | v
      · exact Or.inl ⟨u, rfl⟩
      · exact Or.inr ⟨v, rfl⟩
    let φ_A : A_X → L2Space a := fun q ↦ Classical.choose q.2
    have hφA_eq : ∀ q : A_X, mkU (φ_A q) = q.1 := fun q ↦ Classical.choose_spec q.2
    let φ_B : B_X → L2Space b := fun q ↦ Classical.choose q.2
    have hφB_eq : ∀ q : B_X, mkV (φ_B q) = q.1 := fun q ↦ Classical.choose_spec q.2
    have hncA : IsNonContracting φ_A := by
      rw [isNonContracting_iff]
      intro q₁ q₂
      rw [Subtype.dist_eq, ← hφA_eq q₁, ← hφA_eq q₂, hmkU_dist]
    have hlipA : ∀ q₁ q₂ : A_X, dist (φ_A q₁) (φ_A q₂) ≤ 1 * dist q₁ q₂ := fun q₁ q₂ ↦ by
      rw [one_mul, Subtype.dist_eq, ← hφA_eq q₁, ← hφA_eq q₂, hmkU_dist]
    have hncB : IsNonContracting φ_B := by
      rw [isNonContracting_iff]
      intro q₁ q₂
      rw [Subtype.dist_eq, ← hφB_eq q₁, ← hφB_eq q₂]
      exact hmkV_le _ _
    have hlipB : ∀ q₁ q₂ : B_X, dist (φ_B q₁) (φ_B q₂) ≤ D * dist q₁ q₂ := fun q₁ q₂ ↦ by
      rw [Subtype.dist_eq, ← hφB_eq q₁, ← hφB_eq q₂]
      exact hmkV_ge _ _
    obtain ⟨Ψ, hΨ_nc, hΨ_lip, _, hΨ_presB⟩ :=
      theorem_main_restated_furthermore hAB_X a b le_rfl hD1 hncA hlipA hncB hlipB
    have hΨ_lip' : ∀ x y : X, dist (Ψ x) (Ψ y) ≤ (9 * D + 2) * dist x y := fun x y ↦ by
      have h := hΨ_lip x y
      rwa [show 7 * (1 : ℝ) * D + 2 * (1 + D) = 9 * D + 2 by ring] at h
    let f₁ : L2Space a → L2Space (a + b + 1) := fun u ↦ Ψ (mkU u)
    let f₂ : L2Space b → L2Space (a + b + 1) := fun v ↦ Ψ (mkV (c⁻¹ • v))
    refine ⟨f₁, f₂, isExternalExtension_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · refine IsNonContracting.isBiLipschitzDistortion ?_ ?_
      · rw [isNonContracting_iff]
        intro u₁ u₂
        simpa [f₁, hmkU_dist] using isNonContracting_iff.mp hΨ_nc (mkU u₁) (mkU u₂)
      · intro u₁ u₂
        simpa [f₁, hmkU_dist] using hΨ_lip' (mkU u₁) (mkU u₂)
    · rw [Metric.isBiLipschitzDistortion_iff]
      refine ⟨c⁻¹, inv_pos.mpr hc_pos, fun v₁ v₂ ↦ ?_⟩
      have hq1 : mkV (c⁻¹ • v₁) ∈ B_X := ⟨c⁻¹ • v₁, rfl⟩
      have hq2 : mkV (c⁻¹ • v₂) ∈ B_X := ⟨c⁻¹ • v₂, rfl⟩
      have hv1_eq : φ_B ⟨mkV (c⁻¹ • v₁), hq1⟩ = c⁻¹ • v₁ := hmkV_inj (hφB_eq _)
      have hv2_eq : φ_B ⟨mkV (c⁻¹ • v₂), hq2⟩ = c⁻¹ • v₂ := hmkV_inj (hφB_eq _)
      have hsmul_dist : dist (c⁻¹ • v₁) (c⁻¹ • v₂) = c⁻¹ * dist v₁ v₂ := by
        rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      constructor
      · have hpres := hΨ_presB ⟨mkV (c⁻¹ • v₁), hq1⟩ ⟨mkV (c⁻¹ • v₂), hq2⟩
        rw [hv1_eq, hv2_eq, hsmul_dist] at hpres
        exact hpres
      · calc dist (f₂ v₁) (f₂ v₂)
            ≤ (9 * D + 2) * dist (mkV (c⁻¹ • v₁)) (mkV (c⁻¹ • v₂)) :=
                hΨ_lip' (mkV (c⁻¹ • v₁)) (mkV (c⁻¹ • v₂))
          _ ≤ (9 * D + 2) * dist (c⁻¹ • v₁) (c⁻¹ • v₂) :=
                mul_le_mul_of_nonneg_left (hmkV_le _ _) (by linarith only [hD1])
          _ = (9 * D + 2) * c⁻¹ * dist v₁ v₂ := by rw [hsmul_dist]; ring
    · intro x
      simp only [f₁, f₂, hcomm x, f₀]

/-- Separable Hilbert-space (`lp (fun _ : ℕ ↦ ℝ) 2`) form of `theorem_biLipschitz_extension`. -/
theorem theorem_biLipschitz_extension_ell2 {a b : ℕ∞} {A : Set (L2Space a)} {B : Set (L2Space b)}
    {f : A → B} {D : ℝ} (hD : 0 ≤ D) (hf : Metric.IsBiLipschitzDistortion D f) :
    ∃ (f₁ : L2Space a → lp (fun _ : ℕ ↦ ℝ) 2) (f₂ : L2Space b → lp (fun _ : ℕ ↦ ℝ) 2),
      IsExternalExtension A (fun x ↦ (f x).1) (9 * D + 2) f₁ f₂ := by
  obtain ⟨g₁, g₂, hg⟩ := theorem_biLipschitz_extension hD hf
  obtain ⟨hg₁, hg₂, hcomm⟩ := isExternalExtension_iff.mp hg
  let ι := l2SpaceToEll2 (a + b + 1)
  refine ⟨ι ∘ g₁, ι ∘ g₂, isExternalExtension_iff.mpr ⟨?_, ?_, fun x ↦ by simp [hcomm x]⟩⟩
  · simpa only [mul_one] using ι.isometry.isBiLipschitzDistortion.comp hg₁
  · simpa only [mul_one] using ι.isometry.isBiLipschitzDistortion.comp hg₂

/-! ### Analog for Arbitrary Normed Spaces (Theorem 4.3) and Naor's Corollary (Corollary 4.4) -/

private lemma cardLipschitzExtConst_lt_top (k : ℕ) (M V : Type*)
    [PseudoEMetricSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Metric.cardLipschitzExtConst k M V < ⊤ := by
  have hm := Metric.cardLipschitzExtConst_mono (k₁ := k) (k₂ := max 3 k) (M := M) (X := V)
    (le_max_right 3 k)
  have hu := Metric.cardLipschitzExtConst_le_log_div_log_log (max 3 k) (le_max_left 3 k) M V
  exact (hm.trans hu).trans_lt ENNReal.ofReal_lt_top

private lemma abs_infDist_sub_infDist_le' {X : Type*} [PseudoMetricSpace X] (x y : X)
    (B : Set X) : |Metric.infDist x B - Metric.infDist y B| ≤ dist x y := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using Metric.infDist_le_infDist_add_dist)
  · rw [dist_comm x y]
    exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using Metric.infDist_le_infDist_add_dist)

private lemma lemma_psi_normed {X W : Type*} [MetricSpace X] [Finite X]
    [NormedAddCommGroup W] {A B : Set X} {α D_B lam : ℝ}
    (hα : 0 < α) (hDB : 0 ≤ D_B) (hlam : 0 < lam)
    (hExt : ∀ (S : Set A), S.Finite → S.ncard ≤ A.ncard → ∀ (c : ℝ≥0) (h : S → W),
      LipschitzWith c h →
      ∃ g : A → W, (∀ x : S, g x.1 = h x) ∧
        LipschitzWith (Real.toNNReal lam * c) g)
    {φ_B : B → W} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) :
    ∃ ψ : X → W,
      (∀ a₁ a₂ : A, dist (ψ a₁.1) (ψ a₂.1) ≤ 2 * (1 + 1 / α) * lam * D_B * dist a₁.1 a₂.1) ∧
      (∀ b₁ b₂ : B, dist b₁.1 b₂.1 ≤ dist (ψ b₁.1) (ψ b₂.1) ∧
        dist (ψ b₁.1) (ψ b₂.1) = dist (φ_B b₁) (φ_B b₂) ∧
        dist (ψ b₁.1) (ψ b₂.1) ≤ D_B * dist b₁.1 b₂.1) ∧
      (∀ x ∈ A, ∀ y ∈ B,
        dist x y - (1 + α) * (2 * lam * D_B + 1) * Metric.infDist x B ≤ dist (ψ x) (ψ y) ∧
        dist (ψ x) (ψ y) ≤ (2 * (1 + α) * lam * D_B + (2 + α) * D_B) * dist x y) := by
  classical
  by_cases hBne : B.Nonempty
  · obtain ⟨A', hcov⟩ := lemma_alpha_cover (Set.toFinite A) hα
    have hcov' := isAlphaCover_iff.mp hcov
    have hBcomp : IsCompact B := (Set.toFinite B).isCompact
    have hex_close : ∀ a' : A', ∃ y : B, dist a'.1 y.1 = Metric.infDist a'.1 B := by
      intro a'
      obtain ⟨y, hyB, hy_eq⟩ := hBcomp.exists_infDist_eq_dist hBne a'.1
      exact ⟨⟨y, hyB⟩, hy_eq.symm⟩
    let f : A' → B := fun a' ↦ Classical.choose (hex_close a')
    have hf : ∀ a' : A', dist a'.1 (f a').1 = Metric.infDist a'.1 B :=
      fun a' ↦ Classical.choose_spec (hex_close a')
    have hf_lip : ∀ x y : A', dist (f x) (f y) ≤ 2 * (1 + 1 / α) * dist x y :=
      lemma_f_lipschitz hα hcov f hf
    have hAB_cov : ∀ x ∈ A, x ∈ B →
        ∃ hxA' : x ∈ A', ∀ hxB : x ∈ B, f ⟨x, hxA'⟩ = ⟨x, hxB⟩ := by
      intro x hxA hxB
      obtain ⟨x', hx'A', _, hdx⟩ := hcov'.2.1 x hxA
      have hRx : Metric.infDist x B = 0 := Metric.infDist_zero_of_mem hxB
      rw [hRx, mul_zero] at hdx
      have heq : x = x' := dist_le_zero.mp hdx
      have hxA' : x ∈ A' := heq ▸ hx'A'
      refine ⟨hxA', fun _ ↦ Subtype.ext ?_⟩
      exact (dist_eq_zero.mp ((hf ⟨x, hxA'⟩).trans hRx)).symm
    let S : Set A := {a : A | a.1 ∈ A'}
    let c₀ : ℝ≥0 := Real.toNNReal (2 * (1 + 1 / α) * D_B)
    have hc₀_pos : 0 ≤ 2 * (1 + 1 / α) * D_B := by positivity
    have hc₀_eq : (c₀ : ℝ) = 2 * (1 + 1 / α) * D_B := Real.coe_toNNReal _ hc₀_pos
    let hS : S → W := fun a ↦ φ_B (f ⟨a.1.1, a.2⟩)
    have hhS_lip : LipschitzWith c₀ hS := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [hc₀_eq]
      calc dist (φ_B (f ⟨x.1.1, x.2⟩)) (φ_B (f ⟨y.1.1, y.2⟩))
          ≤ D_B * dist (f ⟨x.1.1, x.2⟩) (f ⟨y.1.1, y.2⟩) := hlipB _ _
        _ ≤ D_B * (2 * (1 + 1 / α) * dist (⟨x.1.1, x.2⟩ : A') ⟨y.1.1, y.2⟩) :=
            mul_le_mul_of_nonneg_left (hf_lip _ _) hDB
        _ = 2 * (1 + 1 / α) * D_B * dist x y := by
            simp only [Subtype.dist_eq]; ring
    obtain ⟨g_A, hgA_ext, hgA_lip⟩ := hExt S (Set.toFinite S)
      (Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite Set.univ) |>.trans
        (by simp [Set.ncard_univ])) c₀ hS hhS_lip
    let ψ : X → W := fun x ↦
      if hxA : x ∈ A then g_A ⟨x, hxA⟩
      else if hxB : x ∈ B then φ_B ⟨x, hxB⟩
      else 0
    have hψ_A : ∀ x (hxA : x ∈ A), ψ x = g_A ⟨x, hxA⟩ := fun x hxA ↦ by simp [ψ, hxA]
    have hψ_B : ∀ x (hxB : x ∈ B), ψ x = φ_B ⟨x, hxB⟩ := fun x hxB ↦ by
      by_cases hxA : x ∈ A
      · obtain ⟨hxA', hfx⟩ := hAB_cov x hxA hxB
        rw [hψ_A x hxA, hgA_ext ⟨⟨x, hxA⟩, hxA'⟩]
        simp [hS, hfx hxB]
      · simp [ψ, hxA, hxB]
    have hψ_A' : ∀ x : A', ψ x.1 = ψ (f x).1 := fun x ↦ by
      have hxA : x.1 ∈ A := hcov'.1 x.2
      rw [hψ_A x.1 hxA, hgA_ext ⟨⟨x.1, hxA⟩, x.2⟩, hψ_B (f x).1 (f x).2]
    have hAA :
        ∀ a₁ a₂ : A, dist (ψ a₁.1) (ψ a₂.1) ≤ 2 * (1 + 1 / α) * lam * D_B * dist a₁.1 a₂.1 := by
      intro a₁ a₂
      rw [hψ_A a₁.1 a₁.2, hψ_A a₂.1 a₂.2]
      calc dist (g_A a₁) (g_A a₂)
          ≤ ((Real.toNNReal lam * c₀ : ℝ≥0) : ℝ) * dist a₁ a₂ := hgA_lip.dist_le_mul a₁ a₂
        _ = 2 * (1 + 1 / α) * lam * D_B * dist a₁.1 a₂.1 := by
            rw [NNReal.coe_mul, Real.coe_toNNReal lam hlam.le, hc₀_eq, Subtype.dist_eq]; ring
    have hBB :
        ∀ b₁ b₂ : B, dist b₁.1 b₂.1 ≤ dist (ψ b₁.1) (ψ b₂.1) ∧
          dist (ψ b₁.1) (ψ b₂.1) = dist (φ_B b₁) (φ_B b₂) ∧
          dist (ψ b₁.1) (ψ b₂.1) ≤ D_B * dist b₁.1 b₂.1 := fun b₁ b₂ ↦ by
      rw [hψ_B b₁.1 b₁.2, hψ_B b₂.1 b₂.2]
      refine ⟨?_, rfl, ?_⟩
      · simpa [Subtype.dist_eq] using isNonContracting_iff.mp hncB b₁ b₂
      · simpa [Subtype.dist_eq] using hlipB b₁ b₂
    refine ⟨ψ, hAA, hBB, fun x hx y hy ↦ ?_⟩
    obtain ⟨a', ha'A', _, hdaa'⟩ := hcov'.2.1 x hx
    let b' : B := f ⟨a', ha'A'⟩
    have hda'b' : dist a' b'.1 = Metric.infDist a' B := hf ⟨a', ha'A'⟩
    have hψ_eq : ψ a' = ψ b'.1 := hψ_A' ⟨a', ha'A'⟩
    have hRx : Metric.infDist x B ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    have ha'A : a' ∈ A := hcov'.1 ha'A'
    have hψ_aa' : dist (ψ x) (ψ a') ≤ 2 * (1 + 1 / α) * lam * D_B * dist x a' :=
      hAA ⟨x, hx⟩ ⟨a', ha'A⟩
    have hψ_bb' : dist (ψ y) (ψ b'.1) ≤ D_B * dist y b'.1 := (hBB ⟨y, hy⟩ b').2.2
    have hcoeff1 : 0 ≤ 2 * (1 + 1 / α) * lam * D_B := by positivity
    have hmul_α : 2 * (1 + 1 / α) * lam * D_B * (α * Metric.infDist x B) =
        2 * (1 + α) * lam * D_B * Metric.infDist x B := by
      have hαne : α ≠ 0 := hα.ne'
      field_simp; ring
    have hψ_aa'_R : dist (ψ x) (ψ a') ≤ 2 * (1 + α) * lam * D_B * Metric.infDist x B := by
      calc dist (ψ x) (ψ a')
          ≤ 2 * (1 + 1 / α) * lam * D_B * dist x a' := hψ_aa'
        _ ≤ 2 * (1 + 1 / α) * lam * D_B * (α * Metric.infDist x B) :=
            mul_le_mul_of_nonneg_left hdaa' hcoeff1
        _ = 2 * (1 + α) * lam * D_B * Metric.infDist x B := hmul_α
    constructor
    · have hbb'_lo : dist (ψ y) (ψ b'.1) ≥ dist y b'.1 := (hBB ⟨y, hy⟩ b').1
      have htri_ψ : dist (ψ y) (ψ b'.1) ≤ dist (ψ x) (ψ y) + dist (ψ x) (ψ a') := by
        calc dist (ψ y) (ψ b'.1)
            ≤ dist (ψ y) (ψ x) + dist (ψ x) (ψ b'.1) := dist_triangle _ _ _
          _ = dist (ψ x) (ψ y) + dist (ψ x) (ψ a') := by rw [dist_comm (ψ y) (ψ x), hψ_eq]
      have htri_d : dist x y ≤ dist y b'.1 + dist x a' + dist a' b'.1 := by
        have h1 := dist_triangle x a' y
        have h2 := dist_triangle a' b'.1 y
        rw [dist_comm b'.1 y] at h2
        linarith
      linarith
    · have hdaa'_d : dist x a' ≤ α * dist x y :=
        hdaa'.trans (mul_le_mul_of_nonneg_left hRx hα.le)
      have hdbb'_d : dist y b'.1 ≤ (2 + α) * dist x y := by
        have htri_d : dist y b'.1 ≤ dist y x + dist x a' + dist a' b'.1 := by
          linarith [dist_triangle y x b'.1, dist_triangle x a' b'.1]
        rw [dist_comm y x, hda'b'] at htri_d
        linarith
      have hψ_tri : dist (ψ x) (ψ y) ≤ dist (ψ x) (ψ a') + dist (ψ y) (ψ b'.1) := by
        calc dist (ψ x) (ψ y)
            ≤ dist (ψ x) (ψ b'.1) + dist (ψ b'.1) (ψ y) := dist_triangle _ _ _
          _ = dist (ψ x) (ψ b'.1) + dist (ψ y) (ψ b'.1) := by rw [dist_comm (ψ b'.1) (ψ y)]
          _ = dist (ψ x) (ψ a') + dist (ψ y) (ψ b'.1) := by rw [← hψ_eq]
      have hcoeff2 : 0 ≤ 2 * (1 + α) * lam * D_B := by positivity
      calc dist (ψ x) (ψ y)
          ≤ dist (ψ x) (ψ a') + dist (ψ y) (ψ b'.1) := hψ_tri
        _ ≤ 2 * (1 + α) * lam * D_B * Metric.infDist x B + D_B * dist y b'.1 :=
            add_le_add hψ_aa'_R hψ_bb'
        _ ≤ 2 * (1 + α) * lam * D_B * dist x y + D_B * ((2 + α) * dist x y) :=
            add_le_add (mul_le_mul_of_nonneg_left hRx hcoeff2)
              (mul_le_mul_of_nonneg_left hdbb'_d hDB)
        _ = (2 * (1 + α) * lam * D_B + (2 + α) * D_B) * dist x y := by ring
  · refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
    · intro a₁ a₂; simp only [dist_self]; exact mul_nonneg (by positivity) dist_nonneg
    · intro b₁ _; exact False.elim (hBne ⟨b₁.1, b₁.2⟩)
    · intro _ _ y hy; exact False.elim (hBne ⟨y, hy⟩)

private lemma cross_noncontracting_real' {d ra rb β u v w : ℝ}
    (hd : 0 ≤ d) (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hβ : 0 ≤ β)
    (hu0 : 0 ≤ u) (hu : d - β * rb ≤ u)
    (hv0 : 0 ≤ v) (hv : d - β * ra ≤ v)
    (hw : √(1 / 2 : ℝ) * β * (ra + rb) ≤ w) :
    d ^ 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
  wlog hle : ra ≤ rb generalizing u v ra rb
  · have hle' : rb ≤ ra := le_of_not_ge hle
    have hswap := this hrb hra hv0 hv hu0 hu (by simpa [add_comm] using hw) hle'
    linarith
  · have hw0 : 0 ≤ √(1 / 2 : ℝ) * β * (ra + rb) := by positivity
    have hw_sq : (1 / 2 : ℝ) * β ^ 2 * (ra + rb) ^ 2 ≤ w ^ 2 := by
      have hsq := pow_le_pow_left₀ hw0 hw 2
      have hsqrt : (√(1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      calc (1 / 2 : ℝ) * β ^ 2 * (ra + rb) ^ 2
          = (√(1 / 2 : ℝ) * β * (ra + rb)) ^ 2 := by rw [mul_pow, mul_pow, hsqrt]
        _ ≤ w ^ 2 := hsq
    by_cases h1 : β * rb ≤ d
    · have h2 : β * ra ≤ d := (mul_le_mul_of_nonneg_left hle hβ).trans h1
      have hu_sq : (d - β * rb) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h1) hu 2
      have hv_sq : (d - β * ra) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h2) hv 2
      have hid : d ^ 2 + (d - β * ra - β * rb) ^ 2 + (1 / 2 : ℝ) * (β * (ra - rb)) ^ 2 =
          (d - β * rb) ^ 2 + (d - β * ra) ^ 2 + (1 / 2 : ℝ) * β ^ 2 * (ra + rb) ^ 2 := by ring
      linarith only [hu_sq, hv_sq, hw_sq, hid,
        sq_nonneg (d - β * ra - β * rb), sq_nonneg (β * (ra - rb))]
    · have h1_lt : d ≤ β * rb := le_of_not_ge h1
      by_cases h2 : β * ra ≤ d
      · have hv_sq : (d - β * ra) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h2) hv 2
        have hcross : 0 ≤ 2 * β * ra * (β * rb - d) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) hra) (sub_nonneg.mpr h1_lt)
        have hid : d ^ 2 + 2 * β * ra * (β * rb - d) + (β * ra) ^ 2 +
            (1 / 2 : ℝ) * (β * (ra - rb)) ^ 2 =
            (d - β * ra) ^ 2 + (1 / 2 : ℝ) * β ^ 2 * (ra + rb) ^ 2 := by ring
        linarith only [sq_nonneg u, hv_sq, hw_sq, hcross, hid,
          sq_nonneg (β * ra), sq_nonneg (β * (ra - rb))]
      · have h2_lt : d ≤ β * ra := le_of_not_ge h2
        have hsum_le : 2 * d ≤ β * (ra + rb) := by linarith only [h1_lt, h2_lt]
        have hd_sq : 4 * d ^ 2 ≤ β ^ 2 * (ra + rb) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hsum_le 2; linarith only [hsq]
        linarith only [sq_nonneg u, sq_nonneg v, sq_nonneg (β * (ra + rb)), hd_sq, hw_sq]

private lemma exists_card_extension_factor {M W : Type*} [PseudoEMetricSpace M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ (Metric.cardLipschitzExtConst k M W).toReal + ε ∧
      ∀ (S : Set M), S.Finite → S.ncard ≤ k → ∀ (c : ℝ≥0) (f : S → W),
        LipschitzWith c f →
        ∃ g : M → W, (∀ x : S, g x.1 = f x) ∧ LipschitzWith (Real.toNNReal lam * c) g := by
  have hlt_top := cardLipschitzExtConst_lt_top k M W
  set E : ℝ := (Metric.cardLipschitzExtConst k M W).toReal
  have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have hE_eq : Metric.cardLipschitzExtConst k M W = ENNReal.ofReal E :=
    (ENNReal.ofReal_toReal hlt_top.ne).symm
  have hlt : Metric.cardLipschitzExtConst k M W < ENNReal.ofReal (E + ε) := by
    rw [hE_eq, ENNReal.ofReal_lt_ofReal_iff (by linarith only [hE_nn, hε])]
    linarith only [hε]
  obtain ⟨lam₀, hlam₀_pos, hlam₀_lt, hext⟩ := Metric.cardLipschitzExtConst_lt_iff.mp hlt
  have hlam₀_le : (lam₀ : ℝ) ≤ E + ε := by
    have hlt' : ENNReal.ofReal (lam₀ : ℝ) < ENNReal.ofReal (E + ε) := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hlam₀_lt
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hE_nn, hε])).mp hlt').le
  refine ⟨(lam₀ : ℝ), hlam₀_pos, hlam₀_le, fun S hSfin hScard c f hf ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc_ne
  · rcases Set.eq_empty_or_nonempty S with rfl | ⟨s₀, hs₀⟩
    · exact ⟨fun _ ↦ 0, fun x ↦ x.2.elim, by rw [mul_zero]; exact LipschitzWith.const _⟩
    · refine ⟨fun _ ↦ f ⟨s₀, hs₀⟩, fun x ↦ ?_, by rw [mul_zero]; exact LipschitzWith.const _⟩
      have h0 : edist (f ⟨s₀, hs₀⟩) (f x) ≤ 0 := by simpa using hf ⟨s₀, hs₀⟩ x
      exact edist_eq_zero.mp (nonpos_iff_eq_zero.mp h0)
  · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc_ne
    have hsem : Metric.lipschitzESeminorm f ≤ c := Metric.lipschitzESeminorm_le_of_lipschitzWith hf
    obtain ⟨g, hg_ext, hg_le⟩ :=
      hext S hSfin hScard f (hsem.trans_lt ENNReal.coe_lt_top)
    have hmul : (lam₀ * c : ℝ≥0) = Real.toNNReal (lam₀ : ℝ) * c := by
      rw [Real.toNNReal_coe]
    have hg_lip : LipschitzWith (Real.toNNReal (lam₀ : ℝ) * c) g := by
      rw [← hmul]
      refine Metric.lipschitzWith_of_lipschitzESeminorm_le (mul_pos hlam₀_pos hc_pos) ?_
      calc Metric.lipschitzESeminorm g
          ≤ (lam₀ : ℝ≥0∞) * Metric.lipschitzESeminorm f := hg_le
        _ ≤ (lam₀ : ℝ≥0∞) * (c : ℝ≥0∞) := mul_le_mul_of_nonneg_left hsem bot_le
        _ = ((lam₀ * c : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul lam₀ c).symm
    exact ⟨g, hg_ext, hg_lip⟩

/-- Union theorem for arbitrary real normed spaces (Theorem 4.3): if a finite metric
space $X = A \cup B$ has subspaces $A, B$ embedding into real normed spaces $U, V$ with
distortions $1 \le D_A, D_B$, then $X$ embeds into $U \oplus_2 V \oplus_2 \mathbb{R}$ with
distortion at most $7(E_A D_B + D_A E_B) + 3(D_A + D_B)$, where
$E_A = e_{|A|}(A, V)$ and $E_B = e_{|B|}(B, U)$. -/
theorem theorem_extension {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ)
    (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hA : ∃ φ_A : A → U, Metric.IsBiLipschitzDistortion D_A φ_A)
    (hB : ∃ φ_B : B → V, Metric.IsBiLipschitzDistortion D_B φ_B) :
    let E_A := (Metric.cardLipschitzExtConst A.ncard A V).toReal
    let E_B := (Metric.cardLipschitzExtConst B.ncard B U).toReal
    ∃ Ψ : X → WithLp 2 (WithLp 2 (U × V) × ℝ),
      Metric.IsBiLipschitzDistortion (7 * (E_A * D_B + D_A * E_B) + 3 * (D_A + D_B)) Ψ := by
  classical
  dsimp only
  set E_A : ℝ := (Metric.cardLipschitzExtConst A.ncard A V).toReal
  set E_B : ℝ := (Metric.cardLipschitzExtConst B.ncard B U).toReal
  set S₀ : ℝ := E_A * D_B + D_A * E_B
  set C : ℝ := 7 * S₀ + 3 * (D_A + D_B)
  have hEA_nn : 0 ≤ E_A := ENNReal.toReal_nonneg
  have hEB_nn : 0 ≤ E_B := ENNReal.toReal_nonneg
  have hS₀_nn : 0 ≤ S₀ := by positivity
  have hC_nn : 0 ≤ C := by positivity
  let ε : ℝ := min 1 (1 / (7 * (D_A + D_B)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_mul : ε * (D_A + D_B) ≤ 1 / 7 := by
    have hle : ε ≤ 1 / (7 * (D_A + D_B)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ D_A + D_B)
    have hpos : (D_A + D_B) ≠ 0 := by linarith only [hDA, hDB]
    rwa [show 1 / (7 * (D_A + D_B)) * (D_A + D_B) = 1 / 7 by field_simp [hpos]] at hmul
  obtain ⟨lam_A, hlamA_pos, hlamA_le, hExtA⟩ := exists_card_extension_factor (M := A) (W := V)
    A.ncard hε_pos
  obtain ⟨lam_B, hlamB_pos, hlamB_le, hExtB⟩ := exists_card_extension_factor (M := B) (W := U)
    B.ncard hε_pos
  obtain ⟨φ_A₀, hφA₀⟩ := hA
  obtain ⟨φ_B₀, hφB₀⟩ := hB
  obtain ⟨φ_A, hφA⟩ := hφA₀.exists_normalized
  obtain ⟨φ_B, hφB⟩ := hφB₀.exists_normalized
  have hncA : IsNonContracting φ_A := isNonContracting_iff.mpr fun x y ↦ (hφA x y).1
  have hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y := fun x y ↦ (hφA x y).2
  have hncB : IsNonContracting φ_B := isNonContracting_iff.mpr fun x y ↦ (hφB x y).1
  have hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y := fun x y ↦ (hφB x y).2
  obtain ⟨ψ_B, hB_AA, hB_BB, hB_AB⟩ := lemma_psi_normed (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith only [hDB]) hlamA_pos hExtA hncB hlipB
  obtain ⟨ψ_A, hA_BB, hA_AA, hA_BA⟩ := lemma_psi_normed (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith only [hDA]) hlamB_pos hExtB hncA hlipA
  set S : ℝ := lam_A * D_B + D_A * lam_B
  have hS_nn : 0 ≤ S := by positivity
  have hS_ub : S ≤ S₀ + 1 / 7 := by
    have h1 : lam_A * D_B ≤ (E_A + ε) * D_B :=
      mul_le_mul_of_nonneg_right hlamA_le (by linarith only [hDB])
    have h2 : D_A * lam_B ≤ D_A * (E_B + ε) :=
      mul_le_mul_of_nonneg_left hlamB_le (by linarith only [hDA])
    dsimp only [S, S₀]
    linarith only [h1, h2, hε_mul]
  let β : ℝ := (3 / 2 : ℝ) * (2 * S + 1)
  let γ : ℝ := √(1 / 2 : ℝ) * β
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hγ_sq : γ ^ 2 = (1 / 2 : ℝ) * β ^ 2 := by
    have hsqrt : (√(1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    dsimp only [γ]; rw [mul_pow, hsqrt]
  let ψ_Δ : X → ℝ := fun x ↦ if x ∈ A then γ * Metric.infDist x B else -(γ * Metric.infDist x A)
  have hψ_Δ_A : ∀ x ∈ A, ψ_Δ x = γ * Metric.infDist x B := fun x hx ↦ by simp [ψ_Δ, hx]
  have hψ_Δ_B : ∀ x ∈ B, ψ_Δ x = -(γ * Metric.infDist x A) := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · rw [hψ_Δ_A x hxA, Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hxA]; ring
    · simp [ψ_Δ, hxA]
  let Ψ : X → WithLp 2 (WithLp 2 (U × V) × ℝ) := fun x ↦
    WithLp.toLp 2 (WithLp.toLp 2 (ψ_A x, ψ_B x), ψ_Δ x)
  have hΨ_sq : ∀ x y : X,
      dist (Ψ x) (Ψ y) ^ 2 =
        dist (ψ_A x) (ψ_A y) ^ 2 + dist (ψ_B x) (ψ_B y) ^ 2 + dist (ψ_Δ x) (ψ_Δ y) ^ 2 :=
    fun x y ↦ by
      simp only [Ψ, dist_eq_norm]
      have hsub :
          WithLp.toLp 2 (WithLp.toLp 2 (ψ_A x, ψ_B x), ψ_Δ x) -
            WithLp.toLp 2 (WithLp.toLp 2 (ψ_A y, ψ_B y), ψ_Δ y) =
            WithLp.toLp 2 (WithLp.toLp 2 (ψ_A x - ψ_A y, ψ_B x - ψ_B y), ψ_Δ x - ψ_Δ y) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hmem_AB : ∀ x : X, x ∈ A ∨ x ∈ B := fun x ↦ by
    have hx : x ∈ A ∪ B := by rw [hAB]; trivial
    exact hx
  have hnc_cross : ∀ x ∈ A, ∀ y ∈ B, dist x y ≤ dist (Ψ x) (Ψ y) := fun x hx y hy ↦ by
    have hlo_A : dist x y - β * Metric.infDist y A ≤ dist (ψ_A x) (ψ_A y) := by
      have h := (hA_BA y hy x hx).1
      rw [dist_comm y x, dist_comm (ψ_A y) (ψ_A x)] at h
      have hβA : (1 + (1 / 2 : ℝ)) * (2 * lam_B * D_A + 1) ≤ β := by
        dsimp only [β, S]; linarith only [show 0 ≤ lam_A * D_B by positivity]
      linarith only [h, mul_le_mul_of_nonneg_right hβA (Metric.infDist_nonneg (x := y) (s := A))]
    have hlo_B : dist x y - β * Metric.infDist x B ≤ dist (ψ_B x) (ψ_B y) := by
      have h := (hB_AB x hx y hy).1
      have hβB : (1 + (1 / 2 : ℝ)) * (2 * lam_A * D_B + 1) ≤ β := by
        dsimp only [β, S]; linarith only [show 0 ≤ D_A * lam_B by positivity]
      linarith only [h, mul_le_mul_of_nonneg_right hβB (Metric.infDist_nonneg (x := x) (s := B))]
    have hlo_Δ : √(1 / 2 : ℝ) * β * (Metric.infDist x B + Metric.infDist y A) ≤
        dist (ψ_Δ x) (ψ_Δ y) := by
      rw [hψ_Δ_A x hx, hψ_Δ_B y hy, Real.dist_eq]
      have hpos : 0 ≤ γ * (Metric.infDist x B + Metric.infDist y A) :=
        mul_nonneg hγ (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
      have heq_sub :
          γ * Metric.infDist x B - -(γ * Metric.infDist y A) =
            γ * (Metric.infDist x B + Metric.infDist y A) := by ring
      rw [heq_sub, abs_of_nonneg hpos]
    have hsq := cross_noncontracting_real' dist_nonneg Metric.infDist_nonneg
      Metric.infDist_nonneg hβ dist_nonneg hlo_A dist_nonneg hlo_B hlo_Δ
    rw [← hΨ_sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq)
  have hnc_Ψ : IsNonContracting Ψ := by
    rw [isNonContracting_iff]
    intro x y
    rcases hmem_AB x with hxA | hxB <;> rcases hmem_AB y with hyA | hyB
    · have h1 := (hA_AA ⟨x, hxA⟩ ⟨y, hyA⟩).1
      have hsq : dist (ψ_A x) (ψ_A y) ^ 2 ≤ dist (Ψ x) (Ψ y) ^ 2 := by
        rw [hΨ_sq]
        linarith only [sq_nonneg (dist (ψ_B x) (ψ_B y)), sq_nonneg (dist (ψ_Δ x) (ψ_Δ y))]
      exact h1.trans (nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq))
    · exact hnc_cross x hxA y hyB
    · rw [dist_comm x y, dist_comm (Ψ x) (Ψ y)]; exact hnc_cross y hyA x hxB
    · have h1 := (hB_BB ⟨x, hxB⟩ ⟨y, hyB⟩).1
      have hsq : dist (ψ_B x) (ψ_B y) ^ 2 ≤ dist (Ψ x) (Ψ y) ^ 2 := by
        rw [hΨ_sq]
        linarith only [sq_nonneg (dist (ψ_A x) (ψ_A y)), sq_nonneg (dist (ψ_Δ x) (ψ_Δ y))]
      exact h1.trans (nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq))
  have hS_poly : (81 / 2 : ℝ) * S ^ 2 + (9 / 2 : ℝ) * S + 9 / 8 ≤
      49 * S₀ ^ 2 + 42 * S₀ * (D_A + D_B) + 8 * D_A ^ 2 + 18 * D_A * D_B + 8 * D_B ^ 2 := by
    have hD_sum : 2 ≤ D_A + D_B := by linarith only [hDA, hDB]
    have hDA_sq : 1 ≤ D_A ^ 2 := by nlinarith only [hDA]
    have hDB_sq : 1 ≤ D_B ^ 2 := by nlinarith only [hDB]
    have hDAB : 1 ≤ D_A * D_B := by nlinarith only [hDA, hDB]
    have h1 : (81 / 2 : ℝ) * S ^ 2 ≤ (81 / 2 : ℝ) * S₀ ^ 2 + (81 / 7 : ℝ) * S₀ + 81 / 98 := by
      have hs : S ^ 2 ≤ (S₀ + 1 / 7) ^ 2 := pow_le_pow_left₀ hS_nn hS_ub 2
      linarith only [hs]
    have h2 : (9 / 2 : ℝ) * S ≤ (9 / 2 : ℝ) * S₀ + 9 / 14 := by linarith only [hS_ub]
    have hS0D : 0 ≤ S₀ * (D_A + D_B - 2) := mul_nonneg hS₀_nn (by linarith only [hD_sum])
    linarith only [h1, h2, hS₀_nn, hS0D, hDA_sq, hDB_sq, hDAB, sq_nonneg S₀]
  have hC_sq_exp : C ^ 2 =
      49 * S₀ ^ 2 + 42 * S₀ * (D_A + D_B) + 9 * D_A ^ 2 + 18 * D_A * D_B + 9 * D_B ^ 2 := by
    dsimp only [C]; ring
  have hlip_AA : ∀ a₁ a₂ : A, dist (Ψ a₁.1) (Ψ a₂.1) ≤ C * dist a₁.1 a₂.1 := by
    intro a₁ a₂
    have h1 : dist (ψ_A a₁.1) (ψ_A a₂.1) ≤ D_A * dist a₁.1 a₂.1 := (hA_AA a₁ a₂).2.2
    have h2 : dist (ψ_B a₁.1) (ψ_B a₂.1) ≤ 6 * (lam_A * D_B) * dist a₁.1 a₂.1 := by
      have h := hB_AA a₁ a₂
      rwa [show 2 * (1 + 1 / (1 / 2 : ℝ)) * lam_A * D_B = 6 * (lam_A * D_B) by ring] at h
    have h3 : dist (ψ_Δ a₁.1) (ψ_Δ a₂.1) ≤ γ * dist a₁.1 a₂.1 := by
      rw [hψ_Δ_A a₁.1 a₁.2, hψ_Δ_A a₂.1 a₂.2, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le' a₁.1 a₂.1 B) hγ
    have hsq1 := pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 := pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 := pow_le_pow_left₀ dist_nonneg h3 2
    have hcoeff : D_A ^ 2 + 36 * (lam_A * D_B) ^ 2 + γ ^ 2 ≤ C ^ 2 := by
      have hlam_S : (lam_A * D_B) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by dsimp only [S]; linarith only [show 0 ≤ D_A * lam_B by positivity]) 2
      have hγ_exp : γ ^ 2 = (9 / 2 : ℝ) * S ^ 2 + (9 / 2 : ℝ) * S + 9 / 8 := by
        rw [hγ_sq]; dsimp only [β]; ring
      linarith only [hS_poly, hC_sq_exp, sq_nonneg D_B, hlam_S, hγ_exp]
    have hsum : dist (Ψ a₁.1) (Ψ a₂.1) ^ 2 ≤ (C * dist a₁.1 a₂.1) ^ 2 := by
      calc dist (Ψ a₁.1) (Ψ a₂.1) ^ 2
          = dist (ψ_A a₁.1) (ψ_A a₂.1) ^ 2 + dist (ψ_B a₁.1) (ψ_B a₂.1) ^ 2 +
              dist (ψ_Δ a₁.1) (ψ_Δ a₂.1) ^ 2 := hΨ_sq a₁.1 a₂.1
        _ ≤ (D_A * dist a₁.1 a₂.1) ^ 2 + (6 * (lam_A * D_B) * dist a₁.1 a₂.1) ^ 2 +
              (γ * dist a₁.1 a₂.1) ^ 2 := add_le_add (add_le_add hsq1 hsq2) hsq3
        _ = (D_A ^ 2 + 36 * (lam_A * D_B) ^ 2 + γ ^ 2) * dist a₁.1 a₂.1 ^ 2 := by ring
        _ ≤ C ^ 2 * dist a₁.1 a₂.1 ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = (C * dist a₁.1 a₂.1) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC_nn dist_nonneg) (by simpa [sq] using hsum)
  have hlip_BB : ∀ b₁ b₂ : B, dist (Ψ b₁.1) (Ψ b₂.1) ≤ C * dist b₁.1 b₂.1 := by
    intro b₁ b₂
    have h1 : dist (ψ_B b₁.1) (ψ_B b₂.1) ≤ D_B * dist b₁.1 b₂.1 := (hB_BB b₁ b₂).2.2
    have h2 : dist (ψ_A b₁.1) (ψ_A b₂.1) ≤ 6 * (D_A * lam_B) * dist b₁.1 b₂.1 := by
      have h := hA_BB b₁ b₂
      rwa [show 2 * (1 + 1 / (1 / 2 : ℝ)) * lam_B * D_A = 6 * (D_A * lam_B) by ring] at h
    have h3 : dist (ψ_Δ b₁.1) (ψ_Δ b₂.1) ≤ γ * dist b₁.1 b₂.1 := by
      rw [hψ_Δ_B b₁.1 b₁.2, hψ_Δ_B b₂.1 b₂.2, Real.dist_eq,
        show -(γ * Metric.infDist b₁.1 A) - -(γ * Metric.infDist b₂.1 A) =
          γ * (Metric.infDist b₂.1 A - Metric.infDist b₁.1 A) by ring,
        abs_mul, abs_of_nonneg hγ, dist_comm b₁.1 b₂.1]
      exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le' b₂.1 b₁.1 A) hγ
    have hsq1 := pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 := pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 := pow_le_pow_left₀ dist_nonneg h3 2
    have hcoeff : D_B ^ 2 + 36 * (D_A * lam_B) ^ 2 + γ ^ 2 ≤ C ^ 2 := by
      have hlam_S : (D_A * lam_B) ^ 2 ≤ S ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by dsimp only [S]; linarith only [show 0 ≤ lam_A * D_B by positivity]) 2
      have hγ_exp : γ ^ 2 = (9 / 2 : ℝ) * S ^ 2 + (9 / 2 : ℝ) * S + 9 / 8 := by
        rw [hγ_sq]; dsimp only [β]; ring
      linarith only [hS_poly, hC_sq_exp, sq_nonneg D_A, hlam_S, hγ_exp]
    have hsum : dist (Ψ b₁.1) (Ψ b₂.1) ^ 2 ≤ (C * dist b₁.1 b₂.1) ^ 2 := by
      calc dist (Ψ b₁.1) (Ψ b₂.1) ^ 2
          = dist (ψ_A b₁.1) (ψ_A b₂.1) ^ 2 + dist (ψ_B b₁.1) (ψ_B b₂.1) ^ 2 +
              dist (ψ_Δ b₁.1) (ψ_Δ b₂.1) ^ 2 := hΨ_sq b₁.1 b₂.1
        _ ≤ (6 * (D_A * lam_B) * dist b₁.1 b₂.1) ^ 2 + (D_B * dist b₁.1 b₂.1) ^ 2 +
              (γ * dist b₁.1 b₂.1) ^ 2 := add_le_add (add_le_add hsq2 hsq1) hsq3
        _ = (D_B ^ 2 + 36 * (D_A * lam_B) ^ 2 + γ ^ 2) * dist b₁.1 b₂.1 ^ 2 := by ring
        _ ≤ C ^ 2 * dist b₁.1 b₂.1 ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = (C * dist b₁.1 b₂.1) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC_nn dist_nonneg) (by simpa [sq] using hsum)
  have hlip_AB : ∀ x ∈ A, ∀ y ∈ B, dist (Ψ x) (Ψ y) ≤ C * dist x y := fun x hx y hy ↦ by
    let s₁ : ℝ := D_A * lam_B
    let s₂ : ℝ := lam_A * D_B
    let ξ_A : ℝ := 3 * s₁ + (5 / 2 : ℝ) * D_A
    let ξ_B : ℝ := 3 * s₂ + (5 / 2 : ℝ) * D_B
    have h1 : dist (ψ_A x) (ψ_A y) ≤ ξ_A * dist x y := by
      have h := (hA_BA y hy x hx).2
      rw [dist_comm y x, dist_comm (ψ_A y) (ψ_A x)] at h
      rwa [show 2 * (1 + (1 / 2 : ℝ)) * lam_B * D_A + (2 + (1 / 2 : ℝ)) * D_A = ξ_A by
        dsimp only [ξ_A, s₁]; ring] at h
    have h2 : dist (ψ_B x) (ψ_B y) ≤ ξ_B * dist x y := by
      have h := (hB_AB x hx y hy).2
      rwa [show 2 * (1 + (1 / 2 : ℝ)) * lam_A * D_B + (2 + (1 / 2 : ℝ)) * D_B = ξ_B by
        dsimp only [ξ_B, s₂]; ring] at h
    have h3 : dist (ψ_Δ x) (ψ_Δ y) ≤ 2 * γ * dist x y := by
      rw [hψ_Δ_A x hx, hψ_Δ_B y hy, Real.dist_eq]
      have hpos : 0 ≤ γ * (Metric.infDist x B + Metric.infDist y A) :=
        mul_nonneg hγ (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
      have heq_sub :
          γ * Metric.infDist x B - -(γ * Metric.infDist y A) =
            γ * (Metric.infDist x B + Metric.infDist y A) := by ring
      rw [heq_sub, abs_of_nonneg hpos]
      have hRx : Metric.infDist x B ≤ dist x y := Metric.infDist_le_dist_of_mem hy
      have hRy : Metric.infDist y A ≤ dist x y := by
        rw [dist_comm x y]; exact Metric.infDist_le_dist_of_mem hx
      calc γ * (Metric.infDist x B + Metric.infDist y A)
          ≤ γ * (dist x y + dist x y) := mul_le_mul_of_nonneg_left (add_le_add hRx hRy) hγ
        _ = 2 * γ * dist x y := by ring
    have hsq1 := pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 := pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 := pow_le_pow_left₀ dist_nonneg h3 2
    have hcoeff : ξ_A ^ 2 + ξ_B ^ 2 + 4 * γ ^ 2 ≤ C ^ 2 := by
      have hs12 : s₁ ^ 2 + s₂ ^ 2 ≤ S ^ 2 := by
        have hs_eq : S = s₁ + s₂ := by dsimp only [S, s₁, s₂]; ring
        have hnn1 : 0 ≤ s₁ := by positivity
        have hnn2 : 0 ≤ s₂ := by positivity
        nlinarith only [hs_eq, mul_nonneg hnn1 hnn2]
      have hcross : s₁ * D_A + s₂ * D_B ≤ S * (D_A + D_B) := by
        have hs_eq : S = s₁ + s₂ := by dsimp only [S, s₁, s₂]; ring
        have hnn1 : 0 ≤ s₁ := by positivity
        have hnn2 : 0 ≤ s₂ := by positivity
        nlinarith only [hs_eq, hnn1, hnn2, hDA, hDB]
      have hγ4 : 4 * γ ^ 2 = 18 * S ^ 2 + 18 * S + 9 / 2 := by
        rw [hγ_sq]; dsimp only [β]; ring
      have hξ_exp : ξ_A ^ 2 + ξ_B ^ 2 + 4 * γ ^ 2 ≤
          27 * S ^ 2 + 15 * S * (D_A + D_B) + 18 * S +
            (25 / 4 : ℝ) * (D_A ^ 2 + D_B ^ 2) + 9 / 2 := by
        have hξA_exp : ξ_A ^ 2 = 9 * s₁ ^ 2 + 15 * s₁ * D_A + (25 / 4 : ℝ) * D_A ^ 2 := by
          dsimp only [ξ_A]; ring
        have hξB_exp : ξ_B ^ 2 = 9 * s₂ ^ 2 + 15 * s₂ * D_B + (25 / 4 : ℝ) * D_B ^ 2 := by
          dsimp only [ξ_B]; ring
        linarith only [hξA_exp, hξB_exp, hγ4, hs12, hcross]
      have h27 : 27 * S ^ 2 ≤ 49 * S₀ ^ 2 + 27 * (2 * S₀ / 7 + (1 / 7 : ℝ) ^ 2) := by
        have hs_sq : S ^ 2 ≤ (S₀ + 1 / 7) ^ 2 := pow_le_pow_left₀ hS_nn hS_ub 2
        nlinarith only [hs_sq, sq_nonneg S₀]
      have h15 : 15 * S * (D_A + D_B) ≤ 15 * S₀ * (D_A + D_B) + (15 / 7 : ℝ) * (D_A + D_B) := by
        have hmul := mul_le_mul_of_nonneg_right hS_ub (by positivity : 0 ≤ 15 * (D_A + D_B))
        linarith only [hmul]
      have h18 : 18 * S ≤ 18 * S₀ + 18 / 7 := by linarith only [hS_ub]
      have hD_sum : 2 ≤ D_A + D_B := by linarith only [hDA, hDB]
      have hDA_sq : 1 ≤ D_A ^ 2 := by nlinarith only [hDA]
      have hDB_sq : 1 ≤ D_B ^ 2 := by nlinarith only [hDB]
      have hDAB : 1 ≤ D_A * D_B := by nlinarith only [hDA, hDB]
      have hrem : 27 * (2 * S₀ / 7 + (1 / 7 : ℝ) ^ 2) + 15 * S₀ * (D_A + D_B) +
          (15 / 7 : ℝ) * (D_A + D_B) + 18 * S₀ + 18 / 7 +
          (25 / 4 : ℝ) * (D_A ^ 2 + D_B ^ 2) + 9 / 2 ≤
          42 * S₀ * (D_A + D_B) + 9 * D_A ^ 2 + 18 * D_A * D_B + 9 * D_B ^ 2 := by
        have hS0D : 0 ≤ S₀ * (D_A + D_B - 2) :=
          mul_nonneg hS₀_nn (by linarith only [hD_sum])
        linarith only [hS₀_nn, hS0D, hD_sum, hDA, hDB, hDA_sq, hDB_sq, hDAB,
          sq_nonneg (D_A - 1), sq_nonneg (D_B - 1), sq_nonneg (D_A - D_B)]
      linarith only [hξ_exp, h27, h15, h18, hrem, hC_sq_exp]
    have hsum : dist (Ψ x) (Ψ y) ^ 2 ≤ (C * dist x y) ^ 2 := by
      calc dist (Ψ x) (Ψ y) ^ 2
          = dist (ψ_A x) (ψ_A y) ^ 2 + dist (ψ_B x) (ψ_B y) ^ 2 +
              dist (ψ_Δ x) (ψ_Δ y) ^ 2 := hΨ_sq x y
        _ ≤ (ξ_A * dist x y) ^ 2 + (ξ_B * dist x y) ^ 2 + (2 * γ * dist x y) ^ 2 :=
              add_le_add (add_le_add hsq1 hsq2) hsq3
        _ = (ξ_A ^ 2 + ξ_B ^ 2 + 4 * γ ^ 2) * dist x y ^ 2 := by ring
        _ ≤ C ^ 2 * dist x y ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = (C * dist x y) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC_nn dist_nonneg) (by simpa [sq] using hsum)
  refine ⟨Ψ, hnc_Ψ.isBiLipschitzDistortion fun x y ↦ ?_⟩
  rcases hmem_AB x with hxA | hxB <;> rcases hmem_AB y with hyA | hyB
  · exact hlip_AA ⟨x, hxA⟩ ⟨y, hyA⟩
  · exact hlip_AB x hxA y hyB
  · rw [dist_comm x y, dist_comm (Ψ x) (Ψ y)]; exact hlip_AB y hyA x hxB
  · exact hlip_BB ⟨x, hxB⟩ ⟨y, hyB⟩

/-- Pure `O(E_A D_B + D_A E_B)` bound in `theorem_extension` whenever `1 ≤ E_A, E_B`. -/
theorem theorem_extension_of_one_le {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ)
    (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hEA : 1 ≤ (Metric.cardLipschitzExtConst A.ncard A V).toReal)
    (hEB : 1 ≤ (Metric.cardLipschitzExtConst B.ncard B U).toReal)
    (hA : ∃ φ_A : A → U, Metric.IsBiLipschitzDistortion D_A φ_A)
    (hB : ∃ φ_B : B → V, Metric.IsBiLipschitzDistortion D_B φ_B) :
    let E_A := (Metric.cardLipschitzExtConst A.ncard A V).toReal
    let E_B := (Metric.cardLipschitzExtConst B.ncard B U).toReal
    ∃ Ψ : X → WithLp 2 (WithLp 2 (U × V) × ℝ),
      Metric.IsBiLipschitzDistortion (10 * (E_A * D_B + D_A * E_B)) Ψ := by
  dsimp only
  obtain ⟨Ψ, hΨ⟩ := theorem_extension hAB U V hDA hDB hA hB
  refine ⟨Ψ, hΨ.mono ?_⟩
  have h1 : D_A ≤ D_A * (Metric.cardLipschitzExtConst B.ncard B U).toReal :=
    le_mul_of_one_le_right (by linarith only [hDA]) hEB
  have h2 : D_B ≤ (Metric.cardLipschitzExtConst A.ncard A V).toReal * D_B :=
    le_mul_of_one_le_left (by linarith only [hDB]) hEA
  linarith only [h1, h2, hDA, hDB]

/-- Non-degenerate normed-space union theorem: when `2 ≤ A.ncard`, `2 ≤ B.ncard`, and both
`U, V` are nontrivial, `1 ≤ E_A, E_B` holds automatically, giving distortion
`10 * (E_A * D_B + D_A * E_B)`. -/
theorem theorem_extension_nontrivial {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (hA2 : 2 ≤ A.ncard) (hB2 : 2 ≤ B.ncard)
    (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] [Nontrivial U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hA : ∃ φ_A : A → U, Metric.IsBiLipschitzDistortion D_A φ_A)
    (hB : ∃ φ_B : B → V, Metric.IsBiLipschitzDistortion D_B φ_B) :
    let E_A := (Metric.cardLipschitzExtConst A.ncard A V).toReal
    let E_B := (Metric.cardLipschitzExtConst B.ncard B U).toReal
    ∃ Ψ : X → WithLp 2 (WithLp 2 (U × V) × ℝ),
      Metric.IsBiLipschitzDistortion (10 * (E_A * D_B + D_A * E_B)) Ψ := by
  have hntA : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : A.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite A)).mpr fun _ hx _ hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨_, hx⟩ : A) ⟨_, hy⟩)
    omega
  have hntB : Nontrivial B := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : B.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite B)).mpr fun _ hx _ hy ↦
      congrArg Subtype.val (Subsingleton.elim (⟨_, hx⟩ : B) ⟨_, hy⟩)
    omega
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  have hEA1 : 1 ≤ Metric.cardLipschitzExtConst A.ncard A V :=
    Metric.one_le_cardLipschitzExtConst hA2 ⟨a₁, a₂, edist_pos.mpr ha, edist_lt_top a₁ a₂⟩
  have hEB1 : 1 ≤ Metric.cardLipschitzExtConst B.ncard B U :=
    Metric.one_le_cardLipschitzExtConst hB2 ⟨b₁, b₂, edist_pos.mpr hb, edist_lt_top b₁ b₂⟩
  have hEA : 1 ≤ (Metric.cardLipschitzExtConst A.ncard A V).toReal := by
    simpa using ENNReal.toReal_mono (cardLipschitzExtConst_lt_top A.ncard A V).ne hEA1
  have hEB : 1 ≤ (Metric.cardLipschitzExtConst B.ncard B U).toReal := by
    simpa using ENNReal.toReal_mono (cardLipschitzExtConst_lt_top B.ncard B U).ne hEB1
  exact theorem_extension_of_one_le hAB U V hDA hDB hEA hEB hA hB

/-- Naor's corollary (`makarychev2016.tex:742-750`): if a finite metric space $X = A \cup B$ on
$n \ge 3$ points has subspaces $A, B$ embedding isometrically into real normed spaces $U, V$, then
$X$ embeds into $U \oplus_2 V \oplus_2 \mathbb{R}$ with distortion at most
$3587 \cdot (\log n / \log \log n)$. -/
theorem corollary_naor {X : Type*} [MetricSpace X] [Fintype X]
    (hcard : 3 ≤ Fintype.card X) {A B : Set X} (hAB : A ∪ B = Set.univ)
    (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hA : ∃ φ_A : A → U, Isometry φ_A) (hB : ∃ φ_B : B → V, Isometry φ_B) :
    ∃ Ψ : X → WithLp 2 (WithLp 2 (U × V) × ℝ),
      Metric.IsBiLipschitzDistortion
        (3587 * (Real.log (Fintype.card X : ℝ) / Real.log (Real.log (Fintype.card X : ℝ)))) Ψ := by
  obtain ⟨φ_A, hφA⟩ := hA
  obtain ⟨φ_B, hφB⟩ := hB
  obtain ⟨Ψ, hΨ⟩ := theorem_extension hAB U V le_rfl le_rfl
    ⟨φ_A, hφA.isBiLipschitzDistortion⟩ ⟨φ_B, hφB.isBiLipschitzDistortion⟩
  set n : ℕ := Fintype.card X
  set q : ℝ := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  have hq_gt : (2.7 : ℝ) < q := by
    have hlog3 : 1 < Real.log (n : ℝ) :=
      (by linarith [Real.log_three_gt_d9] : 1 < Real.log 3).trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hcard))
    have hu_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog3
    have hlu_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog3
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos he_pos)
    rw [Real.log_div hu_pos.ne' he_pos.ne', Real.log_exp] at h1
    have h2 : Real.exp 1 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / Real.exp 1) he_pos.le
      rwa [mul_div_cancel₀ _ he_pos.ne'] at hmul
    have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (lt_div_iff₀ hlu_pos).mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_right h27 hlu_pos) h2)
  have hq_nn : 0 ≤ 256 * q := by linarith only [hq_gt]
  have hA_le : A.ncard ≤ n :=
    (Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite Set.univ)).trans (by simp [n])
  have hB_le : B.ncard ≤ n :=
    (Set.ncard_le_ncard (Set.subset_univ B) (Set.toFinite Set.univ)).trans (by simp [n])
  have hEA_le : (Metric.cardLipschitzExtConst A.ncard A V).toReal ≤ 256 * q := by
    have hle := (Metric.cardLipschitzExtConst_mono (M := A) (X := V) hA_le).trans
      (Metric.cardLipschitzExtConst_le_log_div_log_log n hcard A V)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
    rwa [ENNReal.toReal_ofReal hq_nn] at htr
  have hEB_le : (Metric.cardLipschitzExtConst B.ncard B U).toReal ≤ 256 * q := by
    have hle := (Metric.cardLipschitzExtConst_mono (M := B) (X := U) hB_le).trans
      (Metric.cardLipschitzExtConst_le_log_div_log_log n hcard B U)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle
    rwa [ENNReal.toReal_ofReal hq_nn] at htr
  refine ⟨Ψ, hΨ.mono ?_⟩
  linarith only [hEA_le, hEB_le, hq_gt]

end

end Papers.arxiv_1602_08426
