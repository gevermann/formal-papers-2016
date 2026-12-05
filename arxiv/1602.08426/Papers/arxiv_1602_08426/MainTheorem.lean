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

public import Papers.arxiv_1602_08426.Defs
import Papers.arxiv_1602_08426.Compactness
import PaperLib.Analysis.InnerProductSpace.Kirszbraun

/-!
# Main Theorem: Unions of Euclidean Metric Spaces

This module formalizes the main positive theorem of Konstantin Makarychev and Yury Makarychev,
*"A Union of Euclidean Metric Spaces is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis
2016:14), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1602_08426.lemma_alpha_cover`: existence of an $\alpha$-cover (Lemma 2.4).
* `Papers.arxiv_1602_08426.lemma_f_lipschitz`: Lipschitz bound $2(1 + 1/\alpha)$ for the
  closest-point map $f : A' \to B$ (Lemma 2.5).
* `Papers.arxiv_1602_08426.lemma_psi`: Hilbert-space extension map $\psi : X \to \ell_2^b$ via
  Kirszbraun's theorem (Lemma 2.6).
* `Papers.arxiv_1602_08426.claim_cross_noncontracting`: three-case quadratic non-contraction
  bound for cross pairs $a \in A$, $b \in B$ (Claim 2.8 in Theorem 2.7).
* `Papers.arxiv_1602_08426.theorem_main_finite`,
  `Papers.arxiv_1602_08426.theorem_main_finite_furthermore`: finite-space union theorem
  giving distortion $7 D_A D_B + 2(D_A + D_B)$ for $1 \le D_A, D_B$, distortion $< 8.93$ for
  $D_A = D_B = 1$, and norm preservation on $A$ and $B$.
* `Papers.arxiv_1602_08426.theorem_main_restated`,
  `Papers.arxiv_1602_08426.theorem_main_restated_furthermore`,
  `Papers.arxiv_1602_08426.theorem_main`: full union theorems (Theorem 2.7, Theorem 1.1)
  for arbitrary metric spaces without a separability hypothesis, deriving separability from the
  Hilbert embeddings and passing from finite subsets via `lemma_compactness_two_sided`.
* `Papers.arxiv_1602_08426.unionEuclideanDistortion_le`,
  `Papers.arxiv_1602_08426.unionEuclideanDistortion_one_one_lt`,
  `Papers.arxiv_1602_08426.theorem_main_k_union`: upper bounds on $\mathcal{D}(D_A, D_B)$ and
  finite $k$-union distortion $9^k = 2^{O(k)}$.

## Source correspondence

* Section 1.2, Theorem 1.1 (`makarychev2016.tex:204-213`) — `theorem_main`.
* Section 1.2 (`makarychev2016.tex:219-224`) — `unionEuclideanDistortion_le`,
  `unionEuclideanDistortion_one_one_lt`.
* Section 2, Lemmas 2.4–2.6, Theorem 2.7 & Claim 2.8 (`makarychev2016.tex:274-514`) —
  `lemma_alpha_cover`, `lemma_f_lipschitz`, `lemma_psi`, `claim_cross_noncontracting`,
  `theorem_main_finite`, `theorem_main_restated`.
* Section 5, Question 6 (`makarychev2016.tex:769-772`) — `theorem_main_k_union`.
-/

open Filter Function Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1602_08426

public section

/-! ### $\alpha$-Covers and Closest-Point Maps (Lemmas 2.4 and 2.5) -/

private lemma exists_isAlphaCover_of_card_le {X : Type*} [MetricSpace X] (B : Set X)
    {α : ℝ} (hα : 0 < α) :
    ∀ n : ℕ, ∀ A : Set X, ∀ hA : A.Finite, hA.toFinset.card ≤ n →
      ∃ A' : Set X, IsAlphaCover α A B A'
  | 0, A, hA, hcard => by
    have hAempty : A = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hpos : 0 < hA.toFinset.card := Finset.card_pos.mpr ⟨x, hA.mem_toFinset.mpr hx⟩
      omega
    refine ⟨∅, ?_⟩
    rw [isAlphaCover_iff]
    refine ⟨Set.empty_subset _, fun a ha ↦ ?_, fun a₁ ha₁ ↦ False.elim ha₁⟩
    rw [hAempty] at ha
    exact False.elim ha
  | n + 1, A, hA, hcard => by
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · refine ⟨∅, ?_⟩
      rw [isAlphaCover_iff]
      exact ⟨Set.Subset.rfl, fun _ ha ↦ False.elim ha, fun _ ha₁ ↦ False.elim ha₁⟩
    · have hfin_ne : hA.toFinset.Nonempty := by
        obtain ⟨x, hx⟩ := hAne
        exact ⟨x, hA.mem_toFinset.mpr hx⟩
      obtain ⟨u, hu_fin, hu_min⟩ :=
        Finset.exists_min_image hA.toFinset (fun x ↦ Metric.infDist x B) hfin_ne
      have huA : u ∈ A := hA.mem_toFinset.mp hu_fin
      have hu_le : ∀ a ∈ A, Metric.infDist u B ≤ Metric.infDist a B := fun a ha ↦
        hu_min a (hA.mem_toFinset.mpr ha)
      let Z : Set X := A \ Metric.closedBall u (α * Metric.infDist u B)
      have hZA : Z ⊆ A := Set.sdiff_subset
      have hZ : Z.Finite := hA.subset hZA
      have hu_ball : u ∈ Metric.closedBall u (α * Metric.infDist u B) := by
        rw [Metric.mem_closedBall, dist_self]
        exact mul_nonneg hα.le Metric.infDist_nonneg
      have hZ_ssub : hZ.toFinset ⊂ hA.toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u, hu_fin, fun huZ ↦ ?_⟩
          exact ((hZ.mem_toFinset.mp huZ).2) hu_ball
        · intro x hx
          exact hA.mem_toFinset.mpr (hZA (hZ.mem_toFinset.mp hx))
      have hZ_card : hZ.toFinset.card ≤ n := by
        have hlt := Finset.card_lt_card hZ_ssub
        omega
      obtain ⟨Z', hZ'⟩ := exists_isAlphaCover_of_card_le B hα n Z hZ hZ_card
      rw [isAlphaCover_iff] at hZ'
      rcases hZ' with ⟨hZ'_sub, hZ'_cov, hZ'_sep⟩
      refine ⟨insert u Z', ?_⟩
      rw [isAlphaCover_iff]
      refine ⟨Set.insert_subset huA (hZ'_sub.trans hZA), fun a ha ↦ ?_,
        fun a₁ ha₁ a₂ ha₂ hne ↦ ?_⟩
      · by_cases ha_ball : a ∈ Metric.closedBall u (α * Metric.infDist u B)
        · refine ⟨u, Set.mem_insert u Z', hu_le a ha, ?_⟩
          rw [Metric.mem_closedBall] at ha_ball
          exact ha_ball.trans (mul_le_mul_of_nonneg_left (hu_le a ha) hα.le)
        · have haZ : a ∈ Z := ⟨ha, ha_ball⟩
          obtain ⟨a', ha'Z', ha'_R, ha'_d⟩ := hZ'_cov a haZ
          exact ⟨a', Set.mem_insert_of_mem u ha'Z', ha'_R, ha'_d⟩
      · rcases Set.mem_insert_iff.mp ha₁ with ha₁u | ha₁Z' <;>
          rcases Set.mem_insert_iff.mp ha₂ with ha₂u | ha₂Z'
        · exact False.elim (hne (ha₁u.trans ha₂u.symm))
        · have ha₂_not : a₂ ∉ Metric.closedBall u (α * Metric.infDist u B) :=
            (hZ'_sub ha₂Z').2
          rw [Metric.mem_closedBall, not_le, dist_comm] at ha₂_not
          rw [ha₁u]
          exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hα.le).trans ha₂_not.le
        · have ha₁_not : a₁ ∉ Metric.closedBall u (α * Metric.infDist u B) :=
            (hZ'_sub ha₁Z').2
          rw [Metric.mem_closedBall, not_le] at ha₁_not
          rw [ha₂u]
          exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le).trans ha₁_not.le
        · exact hZ'_sep a₁ ha₁Z' a₂ ha₂Z' hne

/-- Existence of an $\alpha$-cover (Lemma 2.4): for any finite subset $A$ of a metric space
$X$, any subset $B \subseteq X$, and any $\alpha > 0$, there exists an $\alpha$-cover
$A' \subseteq A$ for $A$ with respect to $B$. -/
theorem lemma_alpha_cover {X : Type*} [MetricSpace X] {A B : Set X} (hA : A.Finite)
    {α : ℝ} (hα : 0 < α) : ∃ A' : Set X, IsAlphaCover α A B A' :=
  exists_isAlphaCover_of_card_le B hα hA.toFinset.card A hA le_rfl

private lemma abs_infDist_sub_infDist_le {X : Type*} [PseudoMetricSpace X] (x y : X)
    (B : Set X) : |Metric.infDist x B - Metric.infDist y B| ≤ dist x y := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using Metric.infDist_le_infDist_add_dist)
  · rw [dist_comm x y]
    exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using Metric.infDist_le_infDist_add_dist)

private lemma add_eq_two_mul_min_add_abs_sub (r₁ r₂ : ℝ) :
    r₁ + r₂ = 2 * min r₁ r₂ + |r₁ - r₂| := by
  rcases le_total r₁ r₂ with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

/-- Lipschitz bound for the closest-point map (Lemma 2.5): if $A'$ is an $\alpha$-cover for
$A$ with respect to $B$ ($\alpha > 0$) and $f : A' \to B$ maps each point of $A'$ to a closest
point in $B$, then $\mathrm{dist}(f(x), f(y)) \le 2(1 + 1/\alpha)\,\mathrm{dist}(x, y)$ for all
$x, y \in A'$. -/
theorem lemma_f_lipschitz {X : Type*} [MetricSpace X] {α : ℝ} (hα : 0 < α)
    {A B A' : Set X} (hcov : IsAlphaCover α A B A') (f : A' → B)
    (hf : ∀ a' : A', dist a'.1 (f a').1 = Metric.infDist a'.1 B) :
    ∀ x y : A', dist (f x) (f y) ≤ 2 * (1 + 1 / α) * dist x y := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    simp only [dist_self, mul_zero, le_refl]
  · have hxy_val : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hsep := (isAlphaCover_iff.mp hcov).2.2 x.1 x.2 y.1 y.2 hxy_val
    have hmin_le : min (Metric.infDist x.1 B) (Metric.infDist y.1 B) ≤ dist x.1 y.1 / α := by
      rw [le_div_iff₀ hα, mul_comm]
      exact hsep
    have habs : |Metric.infDist x.1 B - Metric.infDist y.1 B| ≤ dist x.1 y.1 :=
      abs_infDist_sub_infDist_le x.1 y.1 B
    have htri : dist (f x).1 (f y).1 ≤
        dist (f x).1 x.1 + dist x.1 y.1 + dist y.1 (f y).1 := by
      linarith [dist_triangle (f x).1 x.1 (f y).1, dist_triangle x.1 y.1 (f y).1]
    rw [dist_comm (f x).1 x.1, hf x, hf y] at htri
    have hdecomp := add_eq_two_mul_min_add_abs_sub (Metric.infDist x.1 B) (Metric.infDist y.1 B)
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have hsum :
        Metric.infDist x.1 B + dist x.1 y.1 + Metric.infDist y.1 B ≤
          2 * (dist x.1 y.1 / α) + dist x.1 y.1 + dist x.1 y.1 := by
      linarith
    calc dist (f x).1 (f y).1
        ≤ Metric.infDist x.1 B + dist x.1 y.1 + Metric.infDist y.1 B := htri
      _ ≤ 2 * (dist x.1 y.1 / α) + dist x.1 y.1 + dist x.1 y.1 := hsum
      _ = 2 * (1 + 1 / α) * dist x.1 y.1 := by ring

/-! ### Kirszbraun Extension Map $\psi$ (Lemma 2.6) -/

/-- Existence of the one-sided Hilbert-space extension map $\psi : X \to \ell_2^b$ (Lemma 2.6):
for a finite metric space $X$, subsets $A, B \subseteq X$, $\alpha > 0$, $D_A, D_B \ge 0$, and
non-contracting Lipschitz embeddings $\varphi_A : A \to \ell_2^a$ ($D_A$-Lipschitz) and
$\varphi_B : B \to \ell_2^b$ ($D_B$-Lipschitz), there exists $\psi : X \to \ell_2^b$ satisfying
the $A \times A$ Lipschitz bound, $B \times B$ distortion preservation, and two-sided
$A \times B$ distance bounds. -/
theorem lemma_psi {X : Type*} [MetricSpace X] [Finite X] {A B : Set X}
    (a b : ℕ∞) {α D_A D_B : ℝ} (hα : 0 < α) (hDA : 0 ≤ D_A) (hDB : 0 ≤ D_B)
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) :
    ∃ ψ : X → L2Space b,
      (∀ a₁ a₂ : A, dist (ψ a₁.1) (ψ a₂.1) ≤ 2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1) ∧
      (∀ b₁ b₂ : B, dist b₁.1 b₂.1 ≤ dist (ψ b₁.1) (ψ b₂.1) ∧
        dist (ψ b₁.1) (ψ b₂.1) = dist (φ_B b₁) (φ_B b₂) ∧
        dist (ψ b₁.1) (ψ b₂.1) ≤ D_B * dist b₁.1 b₂.1) ∧
      (∀ x ∈ A, ∀ y ∈ B,
        dist x y - (1 + α) * (2 * D_A * D_B + 1) * Metric.infDist x B ≤ dist (ψ x) (ψ y) ∧
        dist (ψ x) (ψ y) ≤ (2 * (1 + α) * D_A * D_B + (2 + α) * D_B) * dist x y) := by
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
      have hfx0 : dist x (f ⟨x, hxA'⟩).1 = 0 := by
        rw [hf ⟨x, hxA'⟩, hRx]
      exact (dist_eq_zero.mp hfx0).symm
    let S : Set (L2Space a) := Set.range (fun x : A' ↦ φ_A ⟨x.1, hcov'.1 x.2⟩)
    let g : L2Space a → L2Space b := fun z ↦
      if h : ∃ x : A', φ_A ⟨x.1, hcov'.1 x.2⟩ = z then φ_B (f h.choose) else 0
    have hφA_inj : Function.Injective φ_A := by
      intro u v huv
      have hle : dist u v ≤ dist (φ_A u) (φ_A v) := isNonContracting_iff.mp hncA u v
      rw [huv, dist_self] at hle
      exact dist_le_zero.mp hle
    have hg_eval : ∀ x : A', g (φ_A ⟨x.1, hcov'.1 x.2⟩) = φ_B (f x) := by
      intro x
      have hex : ∃ x' : A', φ_A ⟨x'.1, hcov'.1 x'.2⟩ = φ_A ⟨x.1, hcov'.1 x.2⟩ := ⟨x, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      have hchoose : hex.choose = x := by
        have hsub := hφA_inj hex.choose_spec
        exact Subtype.ext (congrArg (Subtype.val : A → X) hsub)
      rw [hchoose]
    let L : ℝ := 2 * (1 + 1 / α) * D_B
    have hL : 0 ≤ L := by positivity
    have hg_lip : ∀ u ∈ S, ∀ v ∈ S, dist (g u) (g v) ≤ L * dist u v := by
      rintro u ⟨x, rfl⟩ v ⟨y, rfl⟩
      rw [hg_eval x, hg_eval y]
      have h1 : dist (φ_B (f x)) (φ_B (f y)) ≤ D_B * dist (f x) (f y) := hlipB (f x) (f y)
      have h2 : dist (f x) (f y) ≤ 2 * (1 + 1 / α) * dist x y := hf_lip x y
      have h3 : dist x y ≤ dist (φ_A ⟨x.1, hcov'.1 x.2⟩) (φ_A ⟨y.1, hcov'.1 y.2⟩) := by
        simpa [Subtype.dist_eq] using
          isNonContracting_iff.mp hncA ⟨x.1, hcov'.1 x.2⟩ ⟨y.1, hcov'.1 y.2⟩
      have hcoeff : 0 ≤ 2 * (1 + 1 / α) := by positivity
      calc dist (φ_B (f x)) (φ_B (f y))
          ≤ D_B * dist (f x) (f y) := h1
        _ ≤ D_B * (2 * (1 + 1 / α) * dist x y) := mul_le_mul_of_nonneg_left h2 hDB
        _ ≤ D_B * (2 * (1 + 1 / α) * dist (φ_A ⟨x.1, hcov'.1 x.2⟩) (φ_A ⟨y.1, hcov'.1 y.2⟩)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hcoeff) hDB
        _ = L * dist (φ_A ⟨x.1, hcov'.1 x.2⟩) (φ_A ⟨y.1, hcov'.1 y.2⟩) := by dsimp only [L]; ring
    obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ :=
      InnerProductSpace.exists_dist_le_mul_extension hL hg_lip
    let ψ : X → L2Space b := fun x ↦
      if hxA : x ∈ A then g_ext (φ_A ⟨x, hxA⟩)
      else if hxB : x ∈ B then φ_B ⟨x, hxB⟩
      else 0
    have hψ_A : ∀ x (hxA : x ∈ A), ψ x = g_ext (φ_A ⟨x, hxA⟩) := fun x hxA ↦ by
      simp [ψ, hxA]
    have hψ_B : ∀ x (hxB : x ∈ B), ψ x = φ_B ⟨x, hxB⟩ := fun x hxB ↦ by
      by_cases hxA : x ∈ A
      · obtain ⟨hxA', hfx⟩ := hAB_cov x hxA hxB
        rw [hψ_A x hxA]
        have hmemS : φ_A ⟨x, hxA⟩ ∈ S := ⟨⟨x, hxA'⟩, rfl⟩
        rw [hg_ext_eq hmemS, show (⟨x, hxA⟩ : A) = ⟨(⟨x, hxA'⟩ : A').1, hcov'.1 hxA'⟩ from rfl,
          hg_eval ⟨x, hxA'⟩, hfx hxB]
      · simp [ψ, hxA, hxB]
    have hψ_A' : ∀ x : A', ψ x.1 = ψ (f x).1 := fun x ↦ by
      have hxA : x.1 ∈ A := hcov'.1 x.2
      have hmemS : φ_A ⟨x.1, hxA⟩ ∈ S := ⟨x, rfl⟩
      rw [hψ_A x.1 hxA, hg_ext_eq hmemS, hg_eval x, hψ_B (f x).1 (f x).2]
    have hAA :
        ∀ a₁ a₂ : A, dist (ψ a₁.1) (ψ a₂.1) ≤ 2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1 := by
      intro a₁ a₂
      rw [hψ_A a₁.1 a₁.2, hψ_A a₂.1 a₂.2]
      calc dist (g_ext (φ_A a₁)) (g_ext (φ_A a₂))
          ≤ L * dist (φ_A a₁) (φ_A a₂) := hg_ext_lip (φ_A a₁) (φ_A a₂)
        _ ≤ L * (D_A * dist a₁ a₂) := mul_le_mul_of_nonneg_left (hlipA a₁ a₂) hL
        _ = 2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1 := by
            rw [Subtype.dist_eq]; dsimp only [L]; ring
    have hBB :
        ∀ b₁ b₂ : B, dist b₁.1 b₂.1 ≤ dist (ψ b₁.1) (ψ b₂.1) ∧
          dist (ψ b₁.1) (ψ b₂.1) = dist (φ_B b₁) (φ_B b₂) ∧
          dist (ψ b₁.1) (ψ b₂.1) ≤ D_B * dist b₁.1 b₂.1 := by
      intro b₁ b₂
      rw [hψ_B b₁.1 b₁.2, hψ_B b₂.1 b₂.2]
      refine ⟨?_, rfl, ?_⟩
      · simpa [Subtype.dist_eq] using isNonContracting_iff.mp hncB b₁ b₂
      · simpa [Subtype.dist_eq] using hlipB b₁ b₂
    refine ⟨ψ, hAA, hBB, fun x hx y hy ↦ ?_⟩
    obtain ⟨a', ha'A', hRa', hdaa'⟩ := hcov'.2.1 x hx
    let b' : B := f ⟨a', ha'A'⟩
    have hda'b' : dist a' b'.1 = Metric.infDist a' B := hf ⟨a', ha'A'⟩
    have hψ_eq : ψ a' = ψ b'.1 := hψ_A' ⟨a', ha'A'⟩
    have hRx : Metric.infDist x B ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    have ha'A : a' ∈ A := hcov'.1 ha'A'
    have hψ_aa' : dist (ψ x) (ψ a') ≤ 2 * (1 + 1 / α) * D_A * D_B * dist x a' :=
      hAA ⟨x, hx⟩ ⟨a', ha'A⟩
    have hψ_bb' : dist (ψ y) (ψ b'.1) ≤ D_B * dist y b'.1 :=
      (hBB ⟨y, hy⟩ b').2.2
    have hcoeff1 : 0 ≤ 2 * (1 + 1 / α) * D_A * D_B := by positivity
    have hmul_α : 2 * (1 + 1 / α) * D_A * D_B * (α * Metric.infDist x B) =
        2 * (1 + α) * D_A * D_B * Metric.infDist x B := by
      have hαne : α ≠ 0 := hα.ne'
      field_simp
      ring
    have hψ_aa'_R : dist (ψ x) (ψ a') ≤ 2 * (1 + α) * D_A * D_B * Metric.infDist x B := by
      calc dist (ψ x) (ψ a')
          ≤ 2 * (1 + 1 / α) * D_A * D_B * dist x a' := hψ_aa'
        _ ≤ 2 * (1 + 1 / α) * D_A * D_B * (α * Metric.infDist x B) :=
            mul_le_mul_of_nonneg_left hdaa' hcoeff1
        _ = 2 * (1 + α) * D_A * D_B * Metric.infDist x B := hmul_α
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
      have hcoeff2 : 0 ≤ 2 * (1 + α) * D_A * D_B := by positivity
      calc dist (ψ x) (ψ y)
          ≤ dist (ψ x) (ψ a') + dist (ψ y) (ψ b'.1) := hψ_tri
        _ ≤ 2 * (1 + α) * D_A * D_B * Metric.infDist x B + D_B * dist y b'.1 :=
            add_le_add hψ_aa'_R hψ_bb'
        _ ≤ 2 * (1 + α) * D_A * D_B * dist x y + D_B * ((2 + α) * dist x y) :=
            add_le_add (mul_le_mul_of_nonneg_left hRx hcoeff2)
              (mul_le_mul_of_nonneg_left hdbb'_d hDB)
        _ = (2 * (1 + α) * D_A * D_B + (2 + α) * D_B) * dist x y := by ring
  · refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩
    · intro a₁ a₂
      simp only [dist_self]
      exact mul_nonneg (by positivity) dist_nonneg
    · intro b₁ _
      exact False.elim (hBne ⟨b₁.1, b₁.2⟩)
    · intro _ _ y hy
      exact False.elim (hBne ⟨y, hy⟩)

/-! ### Direct Sum $\Psi = \psi_A \oplus \psi_B \oplus \psi_\Delta$ and Finite Union Theorem -/

private lemma dist_sq_l2SpaceAddOneEquiv (a b : ℕ∞)
    (u₁ u₂ : L2Space a) (v₁ v₂ : L2Space b) (w₁ w₂ : ℝ) :
    dist (l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u₁, v₁), w₁)))
      (l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u₂, v₂), w₂))) ^ 2 =
        dist u₁ u₂ ^ 2 + dist v₁ v₂ ^ 2 + dist w₁ w₂ ^ 2 := by
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
  have hsub :
      WithLp.toLp 2 (WithLp.toLp 2 (u₁, v₁), w₁) - WithLp.toLp 2 (WithLp.toLp 2 (u₂, v₂), w₂) =
        WithLp.toLp 2 (WithLp.toLp 2 (u₁ - u₂, v₁ - v₂), w₁ - w₂) := rfl
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [dist_eq_norm]
  rfl

private lemma cross_noncontracting_real {d ra rb β u v w : ℝ}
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
      nlinarith [sq_nonneg (d - β * ra - β * rb), sq_nonneg (β * (ra - rb))]
    · have h1_lt : d ≤ β * rb := le_of_not_ge h1
      by_cases h2 : β * ra ≤ d
      · have hv_sq : (d - β * ra) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr h2) hv 2
        have hcross : 0 ≤ 2 * β * ra * (β * rb - d) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hβ) hra) (sub_nonneg.mpr h1_lt)
        nlinarith [sq_nonneg u, sq_nonneg (β * (ra - rb)), sq_nonneg (β * ra)]
      · have h2_lt : d ≤ β * ra := le_of_not_ge h2
        have hsum_le : 2 * d ≤ β * (ra + rb) := by nlinarith
        have hd_sq : 4 * d ^ 2 ≤ β ^ 2 * (ra + rb) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hsum_le 2
          linarith
        nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg d]

/-- Cross-pair non-contraction (Claim 2.8 in Theorem 2.7): for $a \in A$ and $b \in B$, the
direct-sum embedding $\Psi = \psi_A \oplus \psi_B \oplus \psi_\Delta$ with
$\gamma = \sqrt{1/2}\,\beta$ satisfies $\|\Psi(a) - \Psi(b)\| \ge d(a, b)$. -/
theorem claim_cross_noncontracting (a b : ℕ∞)
    (u₁ u₂ : L2Space a) (v₁ v₂ : L2Space b) (w₁ w₂ : ℝ)
    {d ra rb β : ℝ} (hd : 0 ≤ d) (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hβ : 0 ≤ β)
    (hu : d - β * rb ≤ dist u₁ u₂)
    (hv : d - β * ra ≤ dist v₁ v₂)
    (hw : √(1 / 2 : ℝ) * β * (ra + rb) ≤ dist w₁ w₂) :
    d ≤ dist (l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u₁, v₁), w₁)))
      (l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (u₂, v₂), w₂))) := by
  have hdist_sq := dist_sq_l2SpaceAddOneEquiv a b u₁ u₂ v₁ v₂ w₁ w₂
  have hgoal_sq := cross_noncontracting_real hd hra hrb hβ dist_nonneg hu dist_nonneg hv hw
  rw [← hdist_sq] at hgoal_sq
  exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hgoal_sq)

private lemma finite_core_construction {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {α D_A D_B C : ℝ} (hα : 0 < α) (hDA : 0 ≤ D_A) (hDB : 0 ≤ D_B) (hC : 0 ≤ C)
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y)
    (hAA_C :
      D_A ^ 2 + 4 * (1 + 1 / α) ^ 2 * D_A ^ 2 * D_B ^ 2 +
        (1 / 2 : ℝ) * ((1 + α) * (2 * D_A * D_B + 1)) ^ 2 ≤ C ^ 2)
    (hBB_C :
      D_B ^ 2 + 4 * (1 + 1 / α) ^ 2 * D_A ^ 2 * D_B ^ 2 +
        (1 / 2 : ℝ) * ((1 + α) * (2 * D_A * D_B + 1)) ^ 2 ≤ C ^ 2)
    (hAB_C :
      (2 * (1 + α) * D_A * D_B + (2 + α) * D_A) ^ 2 +
        (2 * (1 + α) * D_A * D_B + (2 + α) * D_B) ^ 2 +
        4 * ((1 / 2 : ℝ) * ((1 + α) * (2 * D_A * D_B + 1)) ^ 2) ≤ C ^ 2) :
    ∃ Ψ : X → L2Space (a + b + 1),
      IsNonContracting Ψ ∧
      (∀ x y : X, dist (Ψ x) (Ψ y) ≤ C * dist x y) ∧
      (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
      (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1)) := by
  classical
  obtain ⟨ψ_B, hB_AA, hB_BB, hB_AB⟩ :=
    lemma_psi a b hα hDA hDB hncA hlipA hncB hlipB
  obtain ⟨ψ_A, hA_BB, hA_AA, hA_BA⟩ :=
    lemma_psi b a hα hDB hDA hncB hlipB hncA hlipA
  let β : ℝ := (1 + α) * (2 * D_A * D_B + 1)
  let γ : ℝ := √(1 / 2 : ℝ) * β
  have hβ : 0 ≤ β := by positivity
  have hγ : 0 ≤ γ := by positivity
  have hγ_sq : γ ^ 2 = (1 / 2 : ℝ) * β ^ 2 := by
    have hsqrt : (√(1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    dsimp only [γ]
    rw [mul_pow, hsqrt]
  let ψ_Δ : X → ℝ := fun x ↦ if x ∈ A then γ * Metric.infDist x B else -(γ * Metric.infDist x A)
  have hψ_Δ_A : ∀ x ∈ A, ψ_Δ x = γ * Metric.infDist x B := fun x hx ↦ by
    simp only [ψ_Δ, hx, ↓reduceIte]
  have hψ_Δ_B : ∀ x ∈ B, ψ_Δ x = -(γ * Metric.infDist x A) := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · rw [hψ_Δ_A x hxA, Metric.infDist_zero_of_mem hx, Metric.infDist_zero_of_mem hxA]
      ring
    · simp only [ψ_Δ, hxA, ↓reduceIte]
  let Ψ : X → L2Space (a + b + 1) := fun x ↦
    l2SpaceAddOneEquiv a b (WithLp.toLp 2 (WithLp.toLp 2 (ψ_A x, ψ_B x), ψ_Δ x))
  have hΨ_sq : ∀ x y : X,
      dist (Ψ x) (Ψ y) ^ 2 =
        dist (ψ_A x) (ψ_A y) ^ 2 + dist (ψ_B x) (ψ_B y) ^ 2 + dist (ψ_Δ x) (ψ_Δ y) ^ 2 :=
    fun x y ↦ dist_sq_l2SpaceAddOneEquiv a b (ψ_A x) (ψ_A y) (ψ_B x) (ψ_B y) (ψ_Δ x) (ψ_Δ y)
  have hmem_AB : ∀ x : X, x ∈ A ∨ x ∈ B := fun x ↦ by
    have hx : x ∈ A ∪ B := by rw [hAB]; trivial
    exact hx
  have hpres_A : ∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1) := by
    intro u v
    have heq : dist (ψ_A u.1) (ψ_A v.1) = dist (φ_A u) (φ_A v) := (hA_AA u v).2.1
    have hsq : dist (φ_A u) (φ_A v) ^ 2 ≤ dist (Ψ u.1) (Ψ v.1) ^ 2 := by
      rw [hΨ_sq, ← heq]
      have h0 : 0 ≤ dist (ψ_B u.1) (ψ_B v.1) ^ 2 + dist (ψ_Δ u.1) (ψ_Δ v.1) ^ 2 := by positivity
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq)
  have hpres_B : ∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1) := by
    intro u v
    have heq : dist (ψ_B u.1) (ψ_B v.1) = dist (φ_B u) (φ_B v) := (hB_BB u v).2.1
    have hsq : dist (φ_B u) (φ_B v) ^ 2 ≤ dist (Ψ u.1) (Ψ v.1) ^ 2 := by
      rw [hΨ_sq, ← heq]
      have h0 : 0 ≤ dist (ψ_A u.1) (ψ_A v.1) ^ 2 + dist (ψ_Δ u.1) (ψ_Δ v.1) ^ 2 := by positivity
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg (by simpa [sq] using hsq)
  have hnc_cross : ∀ x ∈ A, ∀ y ∈ B, dist x y ≤ dist (Ψ x) (Ψ y) := by
    intro x hx y hy
    have hlo_A : dist x y - β * Metric.infDist y A ≤ dist (ψ_A x) (ψ_A y) := by
      have h := (hA_BA y hy x hx).1
      rw [dist_comm y x, dist_comm (ψ_A y) (ψ_A x),
        show (1 + α) * (2 * D_B * D_A + 1) = β by dsimp only [β]; ring] at h
      exact h
    have hlo_B : dist x y - β * Metric.infDist x B ≤ dist (ψ_B x) (ψ_B y) :=
      (hB_AB x hx y hy).1
    have hlo_Δ : √(1 / 2 : ℝ) * β * (Metric.infDist x B + Metric.infDist y A) ≤
        dist (ψ_Δ x) (ψ_Δ y) := by
      rw [hψ_Δ_A x hx, hψ_Δ_B y hy, Real.dist_eq]
      have hpos : 0 ≤ γ * (Metric.infDist x B + Metric.infDist y A) :=
        mul_nonneg hγ (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
      have heq_sub :
          γ * Metric.infDist x B - -(γ * Metric.infDist y A) =
            γ * (Metric.infDist x B + Metric.infDist y A) := by ring
      rw [heq_sub, abs_of_nonneg hpos]
    exact claim_cross_noncontracting a b (ψ_A x) (ψ_A y) (ψ_B x) (ψ_B y) (ψ_Δ x) (ψ_Δ y)
      dist_nonneg Metric.infDist_nonneg Metric.infDist_nonneg hβ hlo_A hlo_B hlo_Δ
  have hnc_Ψ : IsNonContracting Ψ := by
    rw [isNonContracting_iff]
    intro x y
    rcases hmem_AB x with hxA | hxB <;> rcases hmem_AB y with hyA | hyB
    · exact ((hA_AA ⟨x, hxA⟩ ⟨y, hyA⟩).1).trans (by
        rw [(hA_AA ⟨x, hxA⟩ ⟨y, hyA⟩).2.1]
        exact hpres_A ⟨x, hxA⟩ ⟨y, hyA⟩)
    · exact hnc_cross x hxA y hyB
    · rw [dist_comm x y, dist_comm (Ψ x) (Ψ y)]
      exact hnc_cross y hyA x hxB
    · exact ((hB_BB ⟨x, hxB⟩ ⟨y, hyB⟩).1).trans (by
        rw [(hB_BB ⟨x, hxB⟩ ⟨y, hyB⟩).2.1]
        exact hpres_B ⟨x, hxB⟩ ⟨y, hyB⟩)
  have hlip_AA : ∀ a₁ a₂ : A, dist (Ψ a₁.1) (Ψ a₂.1) ≤ C * dist a₁.1 a₂.1 := by
    intro a₁ a₂
    have h1 : dist (ψ_A a₁.1) (ψ_A a₂.1) ≤ D_A * dist a₁.1 a₂.1 := (hA_AA a₁ a₂).2.2
    have h2 : dist (ψ_B a₁.1) (ψ_B a₂.1) ≤ 2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1 :=
      hB_AA a₁ a₂
    have h3 : dist (ψ_Δ a₁.1) (ψ_Δ a₂.1) ≤ γ * dist a₁.1 a₂.1 := by
      rw [hψ_Δ_A a₁.1 a₁.2, hψ_Δ_A a₂.1 a₂.2, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le a₁.1 a₂.1 B) hγ
    have hsq1 : dist (ψ_A a₁.1) (ψ_A a₂.1) ^ 2 ≤ (D_A * dist a₁.1 a₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 : dist (ψ_B a₁.1) (ψ_B a₂.1) ^ 2 ≤
        (2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 : dist (ψ_Δ a₁.1) (ψ_Δ a₂.1) ^ 2 ≤ (γ * dist a₁.1 a₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h3 2
    have hsum : dist (Ψ a₁.1) (Ψ a₂.1) ^ 2 ≤ (C * dist a₁.1 a₂.1) ^ 2 := by
      calc dist (Ψ a₁.1) (Ψ a₂.1) ^ 2
          = dist (ψ_A a₁.1) (ψ_A a₂.1) ^ 2 + dist (ψ_B a₁.1) (ψ_B a₂.1) ^ 2 +
              dist (ψ_Δ a₁.1) (ψ_Δ a₂.1) ^ 2 := hΨ_sq a₁.1 a₂.1
        _ ≤ (D_A * dist a₁.1 a₂.1) ^ 2 +
              (2 * (1 + 1 / α) * D_A * D_B * dist a₁.1 a₂.1) ^ 2 +
              (γ * dist a₁.1 a₂.1) ^ 2 := add_le_add (add_le_add hsq1 hsq2) hsq3
        _ = (D_A ^ 2 + 4 * (1 + 1 / α) ^ 2 * D_A ^ 2 * D_B ^ 2 + γ ^ 2) *
              dist a₁.1 a₂.1 ^ 2 := by ring
        _ ≤ C ^ 2 * dist a₁.1 a₂.1 ^ 2 := by
              rw [hγ_sq]
              exact mul_le_mul_of_nonneg_right hAA_C (sq_nonneg _)
        _ = (C * dist a₁.1 a₂.1) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC dist_nonneg) (by simpa [sq] using hsum)
  have hlip_BB : ∀ b₁ b₂ : B, dist (Ψ b₁.1) (Ψ b₂.1) ≤ C * dist b₁.1 b₂.1 := by
    intro b₁ b₂
    have h1 : dist (ψ_B b₁.1) (ψ_B b₂.1) ≤ D_B * dist b₁.1 b₂.1 := (hB_BB b₁ b₂).2.2
    have h2 : dist (ψ_A b₁.1) (ψ_A b₂.1) ≤ 2 * (1 + 1 / α) * D_B * D_A * dist b₁.1 b₂.1 :=
      hA_BB b₁ b₂
    have h3 : dist (ψ_Δ b₁.1) (ψ_Δ b₂.1) ≤ γ * dist b₁.1 b₂.1 := by
      rw [hψ_Δ_B b₁.1 b₁.2, hψ_Δ_B b₂.1 b₂.2, Real.dist_eq,
        show -(γ * Metric.infDist b₁.1 A) - -(γ * Metric.infDist b₂.1 A) =
          γ * (Metric.infDist b₂.1 A - Metric.infDist b₁.1 A) by ring,
        abs_mul, abs_of_nonneg hγ]
      rw [dist_comm b₁.1 b₂.1]
      exact mul_le_mul_of_nonneg_left (abs_infDist_sub_infDist_le b₂.1 b₁.1 A) hγ
    have hsq1 : dist (ψ_B b₁.1) (ψ_B b₂.1) ^ 2 ≤ (D_B * dist b₁.1 b₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 : dist (ψ_A b₁.1) (ψ_A b₂.1) ^ 2 ≤
        (2 * (1 + 1 / α) * D_B * D_A * dist b₁.1 b₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 : dist (ψ_Δ b₁.1) (ψ_Δ b₂.1) ^ 2 ≤ (γ * dist b₁.1 b₂.1) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h3 2
    have hsum : dist (Ψ b₁.1) (Ψ b₂.1) ^ 2 ≤ (C * dist b₁.1 b₂.1) ^ 2 := by
      calc dist (Ψ b₁.1) (Ψ b₂.1) ^ 2
          = dist (ψ_A b₁.1) (ψ_A b₂.1) ^ 2 + dist (ψ_B b₁.1) (ψ_B b₂.1) ^ 2 +
              dist (ψ_Δ b₁.1) (ψ_Δ b₂.1) ^ 2 := hΨ_sq b₁.1 b₂.1
        _ ≤ (2 * (1 + 1 / α) * D_B * D_A * dist b₁.1 b₂.1) ^ 2 +
              (D_B * dist b₁.1 b₂.1) ^ 2 + (γ * dist b₁.1 b₂.1) ^ 2 :=
              add_le_add (add_le_add hsq2 hsq1) hsq3
        _ = (D_B ^ 2 + 4 * (1 + 1 / α) ^ 2 * D_A ^ 2 * D_B ^ 2 + γ ^ 2) *
              dist b₁.1 b₂.1 ^ 2 := by ring
        _ ≤ C ^ 2 * dist b₁.1 b₂.1 ^ 2 := by
              rw [hγ_sq]
              exact mul_le_mul_of_nonneg_right hBB_C (sq_nonneg _)
        _ = (C * dist b₁.1 b₂.1) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC dist_nonneg) (by simpa [sq] using hsum)
  have hlip_AB : ∀ x ∈ A, ∀ y ∈ B, dist (Ψ x) (Ψ y) ≤ C * dist x y := by
    intro x hx y hy
    let ξ_A : ℝ := 2 * (1 + α) * D_A * D_B + (2 + α) * D_A
    let ξ_B : ℝ := 2 * (1 + α) * D_A * D_B + (2 + α) * D_B
    have h1 : dist (ψ_A x) (ψ_A y) ≤ ξ_A * dist x y := by
      have h := (hA_BA y hy x hx).2
      rw [dist_comm y x, dist_comm (ψ_A y) (ψ_A x),
        show 2 * (1 + α) * D_B * D_A + (2 + α) * D_A = ξ_A by dsimp only [ξ_A]; ring] at h
      exact h
    have h2 : dist (ψ_B x) (ψ_B y) ≤ ξ_B * dist x y := (hB_AB x hx y hy).2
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
        rw [dist_comm x y]
        exact Metric.infDist_le_dist_of_mem hx
      calc γ * (Metric.infDist x B + Metric.infDist y A)
          ≤ γ * (dist x y + dist x y) := mul_le_mul_of_nonneg_left (add_le_add hRx hRy) hγ
        _ = 2 * γ * dist x y := by ring
    have hsq1 : dist (ψ_A x) (ψ_A y) ^ 2 ≤ (ξ_A * dist x y) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h1 2
    have hsq2 : dist (ψ_B x) (ψ_B y) ^ 2 ≤ (ξ_B * dist x y) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h2 2
    have hsq3 : dist (ψ_Δ x) (ψ_Δ y) ^ 2 ≤ (2 * γ * dist x y) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h3 2
    have hsum : dist (Ψ x) (Ψ y) ^ 2 ≤ (C * dist x y) ^ 2 := by
      calc dist (Ψ x) (Ψ y) ^ 2
          = dist (ψ_A x) (ψ_A y) ^ 2 + dist (ψ_B x) (ψ_B y) ^ 2 +
              dist (ψ_Δ x) (ψ_Δ y) ^ 2 := hΨ_sq x y
        _ ≤ (ξ_A * dist x y) ^ 2 + (ξ_B * dist x y) ^ 2 + (2 * γ * dist x y) ^ 2 :=
              add_le_add (add_le_add hsq1 hsq2) hsq3
        _ = (ξ_A ^ 2 + ξ_B ^ 2 + 4 * γ ^ 2) * dist x y ^ 2 := by ring
        _ ≤ C ^ 2 * dist x y ^ 2 := by
              rw [hγ_sq]
              exact mul_le_mul_of_nonneg_right hAB_C (sq_nonneg _)
        _ = (C * dist x y) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC dist_nonneg) (by simpa [sq] using hsum)
  refine ⟨Ψ, hnc_Ψ, fun x y ↦ ?_, hpres_A, hpres_B⟩
  rcases hmem_AB x with hxA | hxB <;> rcases hmem_AB y with hyA | hyB
  · exact hlip_AA ⟨x, hxA⟩ ⟨y, hyA⟩
  · exact hlip_AB x hxA y hyB
  · rw [dist_comm x y, dist_comm (Ψ x) (Ψ y)]
    exact hlip_AB y hyA x hxB
  · exact hlip_BB ⟨x, hxB⟩ ⟨y, hyB⟩

/-- Finite-space "Furthermore" theorem: given a finite metric space $X = A \cup B$ and
non-contracting embeddings $\varphi_A : A \to \ell_2^a$ ($D_A$-Lipschitz) and
$\varphi_B : B \to \ell_2^b$ ($D_B$-Lipschitz) with $1 \le D_A, D_B$, there exists a
non-contracting map $\Psi : X \to \ell_2^{a+b+1}$ with Lipschitz constant at most
$7 D_A D_B + 2(D_A + D_B)$ preserving the $\varphi_A$- and $\varphi_B$-distances on $A$ and $B$.
-/
theorem theorem_main_finite_furthermore {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) :
    ∃ Ψ : X → L2Space (a + b + 1),
      IsNonContracting Ψ ∧
      (∀ x y : X, dist (Ψ x) (Ψ y) ≤ (7 * D_A * D_B + 2 * (D_A + D_B)) * dist x y) ∧
      (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
      (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1)) := by
  have h1 : 0 ≤ D_A - 1 := sub_nonneg.mpr hDA
  have h2 : 0 ≤ D_B - 1 := sub_nonneg.mpr hDB
  have hAA :
      D_A ^ 2 + 4 * (1 + 1 / (1 / 2 : ℝ)) ^ 2 * D_A ^ 2 * D_B ^ 2 +
        (1 / 2 : ℝ) * ((1 + (1 / 2 : ℝ)) * (2 * D_A * D_B + 1)) ^ 2 ≤
          (7 * D_A * D_B + 2 * (D_A + D_B)) ^ 2 := by
    have hrem : 0 ≤ (17 / 2 : ℝ) * D_A ^ 2 * D_B ^ 2 + 28 * D_A ^ 2 * D_B +
        28 * D_A * D_B ^ 2 + 3 * D_A ^ 2 + (7 / 2 : ℝ) * D_A * D_B + 4 * D_B ^ 2 - 9 / 8 := by
      nlinarith [mul_nonneg h1 h2, sq_nonneg (D_A - 1), sq_nonneg (D_B - 1)]
    linarith
  have hBB :
      D_B ^ 2 + 4 * (1 + 1 / (1 / 2 : ℝ)) ^ 2 * D_A ^ 2 * D_B ^ 2 +
        (1 / 2 : ℝ) * ((1 + (1 / 2 : ℝ)) * (2 * D_A * D_B + 1)) ^ 2 ≤
          (7 * D_A * D_B + 2 * (D_A + D_B)) ^ 2 := by
    have hrem : 0 ≤ (17 / 2 : ℝ) * D_A ^ 2 * D_B ^ 2 + 28 * D_A ^ 2 * D_B +
        28 * D_A * D_B ^ 2 + 4 * D_A ^ 2 + (7 / 2 : ℝ) * D_A * D_B + 3 * D_B ^ 2 - 9 / 8 := by
      nlinarith [mul_nonneg h1 h2, sq_nonneg (D_A - 1), sq_nonneg (D_B - 1)]
    linarith
  have hAB_bnd :
      (2 * (1 + (1 / 2 : ℝ)) * D_A * D_B + (2 + (1 / 2 : ℝ)) * D_A) ^ 2 +
        (2 * (1 + (1 / 2 : ℝ)) * D_A * D_B + (2 + (1 / 2 : ℝ)) * D_B) ^ 2 +
        4 * ((1 / 2 : ℝ) * ((1 + (1 / 2 : ℝ)) * (2 * D_A * D_B + 1)) ^ 2) ≤
          (7 * D_A * D_B + 2 * (D_A + D_B)) ^ 2 := by
    have hrem : 0 ≤ 13 * (D_A ^ 2 * D_B ^ 2 + D_A ^ 2 * D_B + D_B ^ 2 * D_A) -
        (9 / 4 : ℝ) * (D_A ^ 2 + D_B ^ 2) - 10 * D_A * D_B - 9 / 2 := by
      have ha2 : 1 ≤ D_A ^ 2 := by nlinarith
      have hb2 : 1 ≤ D_B ^ 2 := by nlinarith
      have hab : 1 ≤ D_A * D_B := by nlinarith
      nlinarith [mul_nonneg h1 h2, sq_nonneg (D_A - D_B)]
    linarith
  exact finite_core_construction hAB a b (by norm_num : (0 : ℝ) < 1 / 2)
    (by linarith) (by linarith) (by positivity) hncA hlipA hncB hlipB hAA hBB hAB_bnd

private lemma finite_core_one_one_furthermore {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ 1 * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ 1 * dist x y) :
    ∃ Ψ : X → L2Space (a + b + 1),
      IsNonContracting Ψ ∧
      (∀ x y : X, dist (Ψ x) (Ψ y) ≤ (8927 / 1000 : ℝ) * dist x y) ∧
      (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
      (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1)) := by
  exact finite_core_construction hAB a b (α := (3114 / 10000 : ℝ)) (D_A := 1) (D_B := 1)
    (C := 8927 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hncA hlipA hncB hlipB (by norm_num) (by norm_num) (by norm_num)

/-- Finite-space main theorem (Theorem 2.7 for finite $X$): if a finite metric space
$X = A \cup B$ has subspaces $A, B$ embedding into $\ell_2^a, \ell_2^b$ with distortions
$1 \le D_A, D_B$, then $X$ embeds into $\ell_2^{a+b+1}$ with distortion at most
$7 D_A D_B + 2(D_A + D_B)$ (and strictly less than $8.93$ when $D_A = D_B = 1$), together with
the distance-preserving "furthermore" clause. -/
theorem theorem_main_finite {X : Type*} [MetricSpace X] [Finite X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    ((∃ φ_A : A → L2Space a, Metric.IsBiLipschitzDistortion D_A φ_A) →
      (∃ φ_B : B → L2Space b, Metric.IsBiLipschitzDistortion D_B φ_B) →
      ∃ Ψ : X → L2Space (a + b + 1),
        Metric.IsBiLipschitzDistortion (7 * D_A * D_B + 2 * (D_A + D_B)) Ψ) ∧
    (D_A = 1 → D_B = 1 →
      (∃ φ_A : A → L2Space a, Metric.IsBiLipschitzDistortion 1 φ_A) →
      (∃ φ_B : B → L2Space b, Metric.IsBiLipschitzDistortion 1 φ_B) →
      ∃ D : ℝ, D < 8.93 ∧ ∃ Ψ : X → L2Space (a + b + 1),
        Metric.IsBiLipschitzDistortion D Ψ) ∧
    (∀ (φ_A : A → L2Space a) (φ_B : B → L2Space b),
      IsNonContracting φ_A → (∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y) →
      IsNonContracting φ_B → (∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) →
      ∃ Ψ : X → L2Space (a + b + 1),
        IsNonContracting Ψ ∧
        (∀ x y : X, dist (Ψ x) (Ψ y) ≤ (7 * D_A * D_B + 2 * (D_A + D_B)) * dist x y) ∧
        (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
        (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ_A₀, hφA₀⟩ ⟨φ_B₀, hφB₀⟩
    obtain ⟨φ_A, hφA⟩ := hφA₀.exists_normalized
    obtain ⟨φ_B, hφB⟩ := hφB₀.exists_normalized
    obtain ⟨Ψ, hnc, hlip, _, _⟩ := theorem_main_finite_furthermore hAB a b hDA hDB
      (isNonContracting_iff.mpr fun x y ↦ (hφA x y).1) (fun x y ↦ (hφA x y).2)
      (isNonContracting_iff.mpr fun x y ↦ (hφB x y).1) (fun x y ↦ (hφB x y).2)
    exact ⟨Ψ, hnc.isBiLipschitzDistortion hlip⟩
  · rintro _ _ ⟨φ_A₀, hφA₀⟩ ⟨φ_B₀, hφB₀⟩
    obtain ⟨φ_A, hφA⟩ := hφA₀.exists_normalized
    obtain ⟨φ_B, hφB⟩ := hφB₀.exists_normalized
    obtain ⟨Ψ, hnc, hlip, _, _⟩ := finite_core_one_one_furthermore hAB a b
      (isNonContracting_iff.mpr fun x y ↦ (hφA x y).1) (fun x y ↦ (hφA x y).2)
      (isNonContracting_iff.mpr fun x y ↦ (hφB x y).1) (fun x y ↦ (hφB x y).2)
    exact ⟨8927 / 1000, by norm_num, Ψ, hnc.isBiLipschitzDistortion hlip⟩
  · intro φ_A φ_B hncA hlipA hncB hlipB
    exact theorem_main_finite_furthermore hAB a b hDA hDB hncA hlipA hncB hlipB

/-! ### Global Union Theorems via Separability and Compactness -/

private lemma separableSpace_of_union_biLipschitz
    {X : Type*} [MetricSpace X] {A B : Set X} (hAB : A ∪ B = Set.univ)
    {a b : ℕ∞} {D_A D_B : ℝ}
    {φ_A : A → L2Space a} (hA : Metric.IsBiLipschitzDistortion D_A φ_A)
    {φ_B : B → L2Space b} (hB : Metric.IsBiLipschitzDistortion D_B φ_B) :
    TopologicalSpace.SeparableSpace X := by
  have _ : TopologicalSpace.SeparableSpace (L2Space a) := separableSpace_l2Space a
  have _ : TopologicalSpace.SeparableSpace (L2Space b) := separableSpace_l2Space b
  have hsep_subA : TopologicalSpace.SeparableSpace A := hA.isEmbedding.separableSpace
  have hsep_subB : TopologicalSpace.SeparableSpace B := hB.isEmbedding.separableSpace
  have hsepA : TopologicalSpace.IsSeparable A := by
    simpa only [Subtype.coe_image_univ] using
      (TopologicalSpace.isSeparable_univ_iff.mpr hsep_subA).image continuous_subtype_val
  have hsepB : TopologicalSpace.IsSeparable B := by
    simpa only [Subtype.coe_image_univ] using
      (TopologicalSpace.isSeparable_univ_iff.mpr hsep_subB).image continuous_subtype_val
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hAB, TopologicalSpace.isSeparable_union]
  exact ⟨hsepA, hsepB⟩

private lemma compactness_furthermore_reduction
    {X : Type*} [MetricSpace X] {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B C : ℝ}
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y)
    (hfin_constr :
      ∀ (Y : Finset X),
        let AY : Set Y := {y : Y | y.1 ∈ A}
        let BY : Set Y := {y : Y | y.1 ∈ B}
        ∃ ΨY : Y → L2Space (a + b + 1),
          IsNonContracting ΨY ∧
          (∀ x y : Y, dist (ΨY x) (ΨY y) ≤ C * dist x y) ∧
          (∀ u v : AY, dist (φ_A ⟨u.1.1, u.2⟩) (φ_A ⟨v.1.1, v.2⟩) ≤ dist (ΨY u.1) (ΨY v.1)) ∧
          (∀ u v : BY, dist (φ_B ⟨u.1.1, u.2⟩) (φ_B ⟨v.1.1, v.2⟩) ≤ dist (ΨY u.1) (ΨY v.1))) :
    ∃ Ψ : X → L2Space (a + b + 1),
      IsNonContracting Ψ ∧
      (∀ x y : X, dist (Ψ x) (Ψ y) ≤ C * dist x y) ∧
      (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
      (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1)) := by
  have hbiA : Metric.IsBiLipschitzDistortion D_A φ_A := hncA.isBiLipschitzDistortion hlipA
  have hbiB : Metric.IsBiLipschitzDistortion D_B φ_B := hncB.isBiLipschitzDistortion hlipB
  have _ : TopologicalSpace.SeparableSpace X := separableSpace_of_union_biLipschitz hAB hbiA hbiB
  let α_lo : A × A → ℝ := fun p ↦ dist (φ_A p.1) (φ_A p.2)
  let α_hi : A × A → ℝ := fun p ↦ C * dist p.1.1 p.2.1
  let β_lo : B × B → ℝ := fun p ↦ dist (φ_B p.1) (φ_B p.2)
  let β_hi : B × B → ℝ := fun p ↦ C * dist p.1.1 p.2.1
  have hα_lo : Continuous α_lo :=
    (hbiA.continuous.comp continuous_fst).dist (hbiA.continuous.comp continuous_snd)
  have hα_hi : Continuous α_hi := continuous_const.mul
    ((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd))
  have hβ_lo : Continuous β_lo :=
    (hbiB.continuous.comp continuous_fst).dist (hbiB.continuous.comp continuous_snd)
  have hβ_hi : Continuous β_hi := continuous_const.mul
    ((continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd))
  obtain ⟨Ψ, hnc, hlip, hA, hB⟩ :=
    lemma_compactness_two_sided (a + b + 1) C hα_lo hα_hi hβ_lo hβ_hi fun Y ↦ by
      obtain ⟨ΨY, hYnc, hYlip, hYA, hYB⟩ := hfin_constr Y
      refine ⟨ΨY, hYnc, hYlip, fun x y hx hy ↦ ⟨?_, hYlip x y⟩, fun x y hx hy ↦ ⟨?_, hYlip x y⟩⟩
      · exact hYA ⟨x, hx⟩ ⟨y, hy⟩
      · exact hYB ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨Ψ, hnc, hlip, fun u v ↦ (hA u v).1, fun u v ↦ (hB u v).1⟩

/-- Full "Furthermore" theorem (Theorem 2.7 second clause): for any metric space
$X = A \cup B$ (without assuming separability) and non-contracting embeddings
$\varphi_A : A \to \ell_2^a$ ($D_A$-Lipschitz) and $\varphi_B : B \to \ell_2^b$
($D_B$-Lipschitz) with $1 \le D_A, D_B$, there exists a non-contracting embedding
$\Psi : X \to \ell_2^{a+b+1}$ with Lipschitz constant at most $7 D_A D_B + 2(D_A + D_B)$
preserving the $\varphi_A$- and $\varphi_B$-distances on $A$ and $B$. -/
theorem theorem_main_restated_furthermore {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    {φ_A : A → L2Space a} (hncA : IsNonContracting φ_A)
    (hlipA : ∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y)
    {φ_B : B → L2Space b} (hncB : IsNonContracting φ_B)
    (hlipB : ∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) :
    ∃ Ψ : X → L2Space (a + b + 1),
      IsNonContracting Ψ ∧
      (∀ x y : X, dist (Ψ x) (Ψ y) ≤ (7 * D_A * D_B + 2 * (D_A + D_B)) * dist x y) ∧
      (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
      (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1)) := by
  refine compactness_furthermore_reduction hAB a b hncA hlipA hncB hlipB fun Y ↦ ?_
  let AY : Set Y := {y : Y | y.1 ∈ A}
  let BY : Set Y := {y : Y | y.1 ∈ B}
  have hABY : AY ∪ BY = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, AY, BY]
    have hy : y.1 ∈ A ∪ B := by rw [hAB]; trivial
    exact hy
  let φ_AY : AY → L2Space a := fun y ↦ φ_A ⟨y.1.1, y.2⟩
  let φ_BY : BY → L2Space b := fun y ↦ φ_B ⟨y.1.1, y.2⟩
  have hncAY : IsNonContracting φ_AY := by
    rw [isNonContracting_iff]
    intro u v
    simpa [φ_AY, Subtype.dist_eq] using isNonContracting_iff.mp hncA ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
  have hlipAY : ∀ u v : AY, dist (φ_AY u) (φ_AY v) ≤ D_A * dist u v := by
    intro u v
    simpa [φ_AY, Subtype.dist_eq] using hlipA ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
  have hncBY : IsNonContracting φ_BY := by
    rw [isNonContracting_iff]
    intro u v
    simpa [φ_BY, Subtype.dist_eq] using isNonContracting_iff.mp hncB ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
  have hlipBY : ∀ u v : BY, dist (φ_BY u) (φ_BY v) ≤ D_B * dist u v := by
    intro u v
    simpa [φ_BY, Subtype.dist_eq] using hlipB ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
  exact theorem_main_finite_furthermore hABY a b hDA hDB hncAY hlipAY hncBY hlipBY

private lemma theorem_main_restated_one_one_uniform {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {φ_A : A → L2Space a} (hA : Metric.IsBiLipschitzDistortion 1 φ_A)
    {φ_B : B → L2Space b} (hB : Metric.IsBiLipschitzDistortion 1 φ_B) :
    ∃ Ψ : X → L2Space (a + b + 1),
      Metric.IsBiLipschitzDistortion (8927 / 1000 : ℝ) Ψ := by
  obtain ⟨φ_A', hφA'⟩ := hA.exists_normalized
  obtain ⟨φ_B', hφB'⟩ := hB.exists_normalized
  have hncA : IsNonContracting φ_A' := isNonContracting_iff.mpr fun x y ↦ (hφA' x y).1
  have hlipA : ∀ x y : A, dist (φ_A' x) (φ_A' y) ≤ 1 * dist x y := fun x y ↦ (hφA' x y).2
  have hncB : IsNonContracting φ_B' := isNonContracting_iff.mpr fun x y ↦ (hφB' x y).1
  have hlipB : ∀ x y : B, dist (φ_B' x) (φ_B' y) ≤ 1 * dist x y := fun x y ↦ (hφB' x y).2
  obtain ⟨Ψ, hnc, hlip, _, _⟩ :=
    compactness_furthermore_reduction hAB a b hncA hlipA hncB hlipB fun Y ↦ by
      let AY : Set Y := {y : Y | y.1 ∈ A}
      let BY : Set Y := {y : Y | y.1 ∈ B}
      have hABY : AY ∪ BY = Set.univ := by
        ext y
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, AY, BY]
        have hy : y.1 ∈ A ∪ B := by rw [hAB]; trivial
        exact hy
      let φ_AY : AY → L2Space a := fun y ↦ φ_A' ⟨y.1.1, y.2⟩
      let φ_BY : BY → L2Space b := fun y ↦ φ_B' ⟨y.1.1, y.2⟩
      have hncAY : IsNonContracting φ_AY := by
        rw [isNonContracting_iff]
        intro u v
        simpa [φ_AY, Subtype.dist_eq] using isNonContracting_iff.mp hncA ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
      have hlipAY : ∀ u v : AY, dist (φ_AY u) (φ_AY v) ≤ 1 * dist u v := by
        intro u v
        simpa [φ_AY, Subtype.dist_eq] using hlipA ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
      have hncBY : IsNonContracting φ_BY := by
        rw [isNonContracting_iff]
        intro u v
        simpa [φ_BY, Subtype.dist_eq] using isNonContracting_iff.mp hncB ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
      have hlipBY : ∀ u v : BY, dist (φ_BY u) (φ_BY v) ≤ 1 * dist u v := by
        intro u v
        simpa [φ_BY, Subtype.dist_eq] using hlipB ⟨u.1.1, u.2⟩ ⟨v.1.1, v.2⟩
      exact finite_core_one_one_furthermore hABY a b hncAY hlipAY hncBY hlipBY
  exact ⟨Ψ, hnc.isBiLipschitzDistortion hlip⟩

/-- Main restated theorem (Theorem 2.7): for any metric space $X = A \cup B$ (without
assuming separability), if $A$ and $B$ embed into $\ell_2^a$ and $\ell_2^b$ with distortions
$1 \le D_A, D_B$, then $X$ embeds into $\ell_2^{a+b+1}$ with distortion at most
$7 D_A D_B + 2(D_A + D_B)$ (and strictly less than $8.93$ when $D_A = D_B = 1$), together with
the distance-preserving "furthermore" clause. -/
theorem theorem_main_restated {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    ((∃ φ_A : A → L2Space a, Metric.IsBiLipschitzDistortion D_A φ_A) →
      (∃ φ_B : B → L2Space b, Metric.IsBiLipschitzDistortion D_B φ_B) →
      ∃ Ψ : X → L2Space (a + b + 1),
        Metric.IsBiLipschitzDistortion (7 * D_A * D_B + 2 * (D_A + D_B)) Ψ) ∧
    (D_A = 1 → D_B = 1 →
      (∃ φ_A : A → L2Space a, Metric.IsBiLipschitzDistortion 1 φ_A) →
      (∃ φ_B : B → L2Space b, Metric.IsBiLipschitzDistortion 1 φ_B) →
      ∃ D : ℝ, D < 8.93 ∧ ∃ Ψ : X → L2Space (a + b + 1),
        Metric.IsBiLipschitzDistortion D Ψ) ∧
    (∀ (φ_A : A → L2Space a) (φ_B : B → L2Space b),
      IsNonContracting φ_A → (∀ x y : A, dist (φ_A x) (φ_A y) ≤ D_A * dist x y) →
      IsNonContracting φ_B → (∀ x y : B, dist (φ_B x) (φ_B y) ≤ D_B * dist x y) →
      ∃ Ψ : X → L2Space (a + b + 1),
        IsNonContracting Ψ ∧
        (∀ x y : X, dist (Ψ x) (Ψ y) ≤ (7 * D_A * D_B + 2 * (D_A + D_B)) * dist x y) ∧
        (∀ u v : A, dist (φ_A u) (φ_A v) ≤ dist (Ψ u.1) (Ψ v.1)) ∧
        (∀ u v : B, dist (φ_B u) (φ_B v) ≤ dist (Ψ u.1) (Ψ v.1))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨φ_A₀, hφA₀⟩ ⟨φ_B₀, hφB₀⟩
    obtain ⟨φ_A, hφA⟩ := hφA₀.exists_normalized
    obtain ⟨φ_B, hφB⟩ := hφB₀.exists_normalized
    obtain ⟨Ψ, hnc, hlip, _, _⟩ := theorem_main_restated_furthermore hAB a b hDA hDB
      (isNonContracting_iff.mpr fun x y ↦ (hφA x y).1) (fun x y ↦ (hφA x y).2)
      (isNonContracting_iff.mpr fun x y ↦ (hφB x y).1) (fun x y ↦ (hφB x y).2)
    exact ⟨Ψ, hnc.isBiLipschitzDistortion hlip⟩
  · rintro _ _ ⟨φ_A, hφA⟩ ⟨φ_B, hφB⟩
    obtain ⟨Ψ, hΨ⟩ := theorem_main_restated_one_one_uniform hAB a b hφA hφB
    exact ⟨8927 / 1000, by norm_num, Ψ, hΨ⟩
  · intro φ_A φ_B hncA hlipA hncB hlipB
    exact theorem_main_restated_furthermore hAB a b hDA hDB hncA hlipA hncB hlipB

/-- Main theorem (Theorem 1.1): if a metric space $X = A \cup B$ has subspaces $A$ and $B$
embedding into $\ell_2^a$ and $\ell_2^b$ with distortions $1 \le D_A, D_B$, then $X$ embeds into
$\ell_2^{a+b+1}$ with distortion at most $7 D_A D_B + 2(D_A + D_B)$ (and strictly less than
$8.93$ if $D_A = D_B = 1$). -/
theorem theorem_main {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) (a b : ℕ∞)
    {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hA : ∃ φ_A : A → L2Space a, Metric.IsBiLipschitzDistortion D_A φ_A)
    (hB : ∃ φ_B : B → L2Space b, Metric.IsBiLipschitzDistortion D_B φ_B) :
    (∃ Ψ : X → L2Space (a + b + 1),
      Metric.IsBiLipschitzDistortion (7 * D_A * D_B + 2 * (D_A + D_B)) Ψ) ∧
    (D_A = 1 → D_B = 1 → ∃ D : ℝ, D < 8.93 ∧
      ∃ Ψ : X → L2Space (a + b + 1), Metric.IsBiLipschitzDistortion D Ψ) := by
  have hmain := theorem_main_restated hAB a b hDA hDB
  refine ⟨hmain.1 hA hB, fun h1 h2 ↦ ?_⟩
  subst h1
  subst h2
  exact hmain.2.1 rfl rfl hA hB

/-! ### Optimal Universal Distortion $\mathcal{D}(D_A, D_B)$ and $k$-Union Bound -/

private lemma exists_ell2_of_union {X : Type*} [MetricSpace X]
    {A B : Set X} (hAB : A ∪ B = Set.univ) {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hf : ∃ f : A → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_A f)
    (hg : ∃ g : B → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_B g) :
    ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2,
      Metric.IsBiLipschitzDistortion (7 * D_A * D_B + 2 * (D_A + D_B)) h := by
  obtain ⟨f, hfD⟩ := hf
  obtain ⟨g, hgD⟩ := hg
  have hf' : Metric.IsBiLipschitzDistortion D_A (l2SpaceTopEquiv.symm ∘ f) := by
    simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hfD
  have hg' : Metric.IsBiLipschitzDistortion D_B (l2SpaceTopEquiv.symm ∘ g) := by
    simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hgD
  obtain ⟨Ψ, hΨ⟩ := (theorem_main hAB ⊤ ⊤ hDA hDB ⟨_, hf'⟩ ⟨_, hg'⟩).1
  refine ⟨l2SpaceToEll2 (⊤ + ⊤ + 1) ∘ Ψ, ?_⟩
  simpa only [mul_one] using (l2SpaceToEll2 (⊤ + ⊤ + 1)).isometry.isBiLipschitzDistortion.comp hΨ

/-- General upper bound on the optimal union distortion (`makarychev2016.tex:222`):
$\mathcal{D}(D_A, D_B) \le 7 D_A D_B + 2(D_A + D_B)$ for $1 \le D_A, D_B$. -/
theorem unionEuclideanDistortion_le {D_A D_B : ℝ} (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    unionEuclideanDistortion D_A D_B ≤ ENNReal.ofReal (7 * D_A * D_B + 2 * (D_A + D_B)) := by
  rw [unionEuclideanDistortion_def]
  let M : ℝ≥0 := ⟨7 * D_A * D_B + 2 * (D_A + D_B), by positivity⟩
  have hM : (M : ℝ≥0∞) = ENNReal.ofReal (7 * D_A * D_B + 2 * (D_A + D_B)) :=
    ENNReal.ofReal_coe_nnreal.symm
  rw [← hM]
  refine iSup_le fun X ↦ iSup_le fun _ ↦ iSup_le fun A ↦ iSup_le fun B ↦
    iSup_le fun hAB ↦ iSup_le fun hf ↦ iSup_le fun hg ↦ ?_
  exact iInf₂_le M (exists_ell2_of_union hAB hDA hDB hf hg)

/-- Isometric union upper bound (`makarychev2016.tex:222`): $\mathcal{D}(1, 1) < 8.93$. -/
theorem unionEuclideanDistortion_one_one_lt :
    unionEuclideanDistortion 1 1 < ENNReal.ofReal 8.93 := by
  let M₀ : ℝ≥0 := ⟨8927 / 1000, by norm_num⟩
  have hle : unionEuclideanDistortion 1 1 ≤ (M₀ : ℝ≥0∞) := by
    rw [unionEuclideanDistortion_def]
    refine iSup_le fun X ↦ iSup_le fun _ ↦ iSup_le fun A ↦ iSup_le fun B ↦
      iSup_le fun hAB ↦ iSup_le fun ⟨f, hf⟩ ↦ iSup_le fun ⟨g, hg⟩ ↦ ?_
    have hf' : Metric.IsBiLipschitzDistortion 1 (l2SpaceTopEquiv.symm ∘ f) := by
      simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hf
    have hg' : Metric.IsBiLipschitzDistortion 1 (l2SpaceTopEquiv.symm ∘ g) := by
      simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hg
    obtain ⟨Ψ, hΨ⟩ := theorem_main_restated_one_one_uniform hAB ⊤ ⊤ hf' hg'
    have hcomp : Metric.IsBiLipschitzDistortion (M₀ : ℝ) (l2SpaceToEll2 (⊤ + ⊤ + 1) ∘ Ψ) := by
      change Metric.IsBiLipschitzDistortion (8927 / 1000 : ℝ) (l2SpaceToEll2 (⊤ + ⊤ + 1) ∘ Ψ)
      simpa only [mul_one] using
        (l2SpaceToEll2 (⊤ + ⊤ + 1)).isometry.isBiLipschitzDistortion.comp hΨ
    exact iInf₂_le M₀ ⟨l2SpaceToEll2 (⊤ + ⊤ + 1) ∘ Ψ, hcomp⟩
  have hlt : (M₀ : ℝ≥0∞) < ENNReal.ofReal 8.93 := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    change (8927 / 1000 : ℝ) < 8.93
    norm_num
  exact lt_of_le_of_lt hle hlt

private noncomputable def kUnionBound (k : ℕ) : ℝ :=
  if k = 0 then 1 else (5 / 4 : ℝ) * (9 : ℝ) ^ (k - 1) - 1 / 4

private lemma one_le_kUnionBound (k : ℕ) : 1 ≤ kUnionBound k := by
  cases k with
  | zero => simp [kUnionBound]
  | succ n =>
    simp only [kUnionBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (1 : ℝ) ≤ (9 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

private lemma kUnionBound_le_pow_nine (k : ℕ) : kUnionBound k ≤ (9 : ℝ) ^ k := by
  cases k with
  | zero => simp [kUnionBound]
  | succ n =>
    simp only [kUnionBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
    have hpow : (0 : ℝ) ≤ (9 : ℝ) ^ n := by positivity
    linarith

private lemma kUnionBound_step {n : ℕ} (hn : 1 ≤ n) :
    7 * kUnionBound n * 1 + 2 * (kUnionBound n + 1) = kUnionBound (n + 1) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    simp only [kUnionBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
    ring

private lemma theorem_main_k_union_aux :
    ∀ k : ℕ, ∀ {X : Type*} [MetricSpace X] {A : Fin k → Set X},
      (⋃ i, A i = Set.univ) →
      (∀ i : Fin k, ∃ f : A i → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion 1 f) →
      ∃ f : X → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion (kUnionBound k) f
  | 0, X, _, A, hcov, _ => by
    have hempty : IsEmpty X := ⟨fun x ↦ by
      have hx : x ∈ ⋃ i : Fin 0, A i := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨i, _⟩
      exact Fin.elim0 i⟩
    exact ⟨isEmptyElim, Metric.IsBiLipschitzDistortion.of_subsingleton _ _⟩
  | 1, X, _, A, hcov, hiso => by
    obtain ⟨f₀, hf₀⟩ := hiso 0
    have hA0 : ∀ x : X, x ∈ A 0 := fun x ↦ by
      have hx : x ∈ ⋃ i : Fin 1, A i := by rw [hcov]; trivial
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      rwa [Fin.eq_zero i] at hi
    refine ⟨fun x ↦ f₀ ⟨x, hA0 x⟩, ?_⟩
    obtain ⟨c, hc, h⟩ := Metric.isBiLipschitzDistortion_iff.mp hf₀
    rw [Metric.isBiLipschitzDistortion_iff]
    refine ⟨c, hc, fun x y ↦ ?_⟩
    have hxy := h ⟨x, hA0 x⟩ ⟨y, hA0 y⟩
    have hkb : kUnionBound 1 = 1 := by norm_num [kUnionBound]
    rw [hkb]
    simpa [Subtype.dist_eq] using hxy
  | n + 2, X, _, A, hcov, hiso => by
    let U : Set X := ⋃ i : Fin (n + 1), A i.castSucc
    let V : Set X := A (Fin.last (n + 1))
    have hUV : U ∪ V = Set.univ := by
      rw [← hcov]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, U, V]
      constructor
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last (n + 1), hlast⟩
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hlast ↦ Or.inr hlast) (fun j hj ↦ Or.inl ⟨j, hj⟩) i hi
    let A' : Fin (n + 1) → Set U := fun i ↦ ((↑) : U → X) ⁻¹' A i.castSucc
    have hcov' : ⋃ i : Fin (n + 1), A' i = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true, A']
      exact Set.mem_iUnion.mp u.2
    have hiso' : ∀ i : Fin (n + 1),
        ∃ f : A' i → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion 1 f := by
      intro i
      obtain ⟨fi, hfi⟩ := hiso i.castSucc
      let emb : A' i → A i.castSucc := fun y ↦ ⟨y.1.1, y.2⟩
      have hemb : Isometry emb := Isometry.of_dist_eq fun _ _ ↦ rfl
      refine ⟨fi ∘ emb, ?_⟩
      simpa only [mul_one] using hfi.comp hemb.isBiLipschitzDistortion
    obtain ⟨fU, hfU⟩ := theorem_main_k_union_aux (n + 1) hcov' hiso'
    obtain ⟨fV, hfV⟩ := hiso (Fin.last (n + 1))
    have hfU' :
        Metric.IsBiLipschitzDistortion (kUnionBound (n + 1)) (l2SpaceTopEquiv.symm ∘ fU) := by
      simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hfU
    have hfV' : Metric.IsBiLipschitzDistortion 1 (l2SpaceTopEquiv.symm ∘ fV) := by
      simpa only [mul_one] using (l2SpaceTopEquiv.symm.isometry.isBiLipschitzDistortion).comp hfV
    obtain ⟨Ψ, hΨ⟩ :=
      (theorem_main hUV ⊤ ⊤ (one_le_kUnionBound (n + 1)) le_rfl ⟨_, hfU'⟩ ⟨_, hfV'⟩).1
    rw [kUnionBound_step (by omega : 1 ≤ n + 1)] at hΨ
    refine ⟨l2SpaceToEll2 (⊤ + ⊤ + 1) ∘ Ψ, ?_⟩
    simpa only [mul_one] using
      (l2SpaceToEll2 (⊤ + ⊤ + 1)).isometry.isBiLipschitzDistortion.comp hΨ

/-- Finite $k$-union bound (`makarychev2016.tex:769-772`): if a metric space $X$ is covered by
$k$ subspaces $A_0, \dots, A_{k-1}$ each embedding isometrically into $\ell_2$, then $X$ embeds
into $\ell_2$ with distortion at most $9^k = 2^{O(k)}$. -/
theorem theorem_main_k_union {X : Type*} [MetricSpace X] {k : ℕ} {A : Fin k → Set X}
    (hcov : ⋃ i, A i = Set.univ)
    (hiso : ∀ i : Fin k, ∃ f : A i → lp (fun _ : ℕ ↦ ℝ) 2, Isometry f) :
    ∃ f : X → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion ((9 : ℝ) ^ k) f := by
  obtain ⟨f, hf⟩ := theorem_main_k_union_aux k hcov fun i ↦ by
    obtain ⟨fi, hfi⟩ := hiso i
    exact ⟨fi, hfi.isBiLipschitzDistortion⟩
  exact ⟨f, hf.mono (kUnionBound_le_pow_nine k)⟩

end

end Papers.arxiv_1602_08426
