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

public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Data.ENat.Basic
public import Mathlib.Topology.MetricSpace.Infsep

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Shared Definitions for Unions of Euclidean Metric Spaces

This module defines the shared carriers, predicates, and Hilbert-space identifications used across
the formalization of Konstantin Makarychev and Yury Makarychev, *"A Union of Euclidean Metric
Spaces is Euclidean"* (`arXiv:1602.08426`, Discrete Analysis 2016:14).

## Main declarations

* `Papers.arxiv_1602_08426.L2Index`, `Papers.arxiv_1602_08426.L2Space`: unified carrier
  $\ell_2^m$ for $m \in \mathbb{N} \cup \{\infty\}$, together with linear isometries
  `l2SpaceFinEquiv`, `l2SpaceTopEquiv`, `l2SpaceAddOneEquiv`, and `l2SpaceToEll2`, plus
  `separableSpace_l2Space`.
* `Papers.arxiv_1602_08426.IsNonContracting`: predicate for non-contracting maps between
  pseudometric spaces, with `_def`, `_iff`, and distortion bridge lemmas.
* `Papers.arxiv_1602_08426.IsAlphaCover`: $\alpha$-cover of a metric subset $A$ with respect to
  $B$ using `Metric.infDist`.
* `Papers.arxiv_1602_08426.IsExternalExtension`: external bi-Lipschitz extension of a map between
  subspaces of metric/normed spaces.
* `Papers.arxiv_1602_08426.unionEuclideanDistortion`: optimal universal distortion
  $\mathcal{D}(D_A, D_B)$ for unions of two metric subspaces embedding into $\ell_2$ with
  distortions $D_A$ and $D_B$.

## Source correspondence

* Section 1.1 (`makarychev2016.tex:188-200`) — `L2Space`, `l2SpaceFinEquiv`, `l2SpaceTopEquiv`,
  `IsNonContracting`.
* Section 1.2 (`makarychev2016.tex:219-224`) — `unionEuclideanDistortion`.
* Section 2, Definitions 2.1–2.3 (`makarychev2016.tex:255-272`) — `IsAlphaCover` (with
  `Metric.closedBall` and `Metric.infDist`).
* Section 4.1, Definition 4.1 (`makarychev2016.tex:660-667`) — `IsExternalExtension`.
-/

open scoped ENNReal NNReal

namespace Papers.arxiv_1602_08426

/-! ### Unified Hilbert space $\ell_2^m$ for $m \in \mathbb{N} \cup \{\infty\}$ -/

/-- Index type for coordinates of $\ell_2^m$ ($m \in \mathbb{N} \cup \{\infty\}$): finite indices
`0, ..., m - 1` when `m` is finite, and all of `ℕ` when `m = ⊤`. -/
public abbrev L2Index (m : ℕ∞) : Type := {n : ℕ // (n : ℕ∞) < m}

/-- Unified carrier for $m$-dimensional Euclidean space $\ell_2^m$ (for finite $m$) and the
separable real Hilbert space $\ell_2^\infty$ (for $m = \top$). -/
public abbrev L2Space (m : ℕ∞) : Type := lp (fun _ : L2Index m ↦ ℝ) 2

public section

/-- Every $\ell_2^m$ ($m \in \mathbb{N} \cup \{\infty\}$) is separable. -/
theorem separableSpace_l2Space (m : ℕ∞) : TopologicalSpace.SeparableSpace (L2Space m) :=
  lp.separableSpace (by norm_num)

private lemma memℓp_comp_equiv {ι κ : Type*} (e : ι ≃ κ) (f : lp (fun _ : ι ↦ ℝ) 2) :
    Memℓp (fun k : κ ↦ f (e.symm k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact e.symm.summable_iff.mpr hf

/-- Reindexing `lp (fun _ : ι ↦ ℝ) 2` along an equivalence `e : ι ≃ κ` is a linear isometry
equivalence. -/
private noncomputable def lpCongrLeft {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : ι ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : κ ↦ ℝ) 2 where
  toFun f := ⟨fun k ↦ f (e.symm k), memℓp_comp_equiv e f⟩
  invFun g := ⟨fun i ↦ g (e i), memℓp_comp_equiv e.symm g⟩
  left_inv f := by ext i; simp
  right_inv g := by ext k; simp
  map_add' f g := by ext k; rfl
  map_smul' c f := by ext k; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.symm.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

private lemma memℓp_sum_elim {ι κ : Type*}
    (f : lp (fun _ : ι ↦ ℝ) 2) (g : lp (fun _ : κ ↦ ℝ) 2) :
    Memℓp (Sum.elim (⇑f) (⇑g)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hg := (lp.memℓp g).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact Summable.sum (f := fun x : ι ⊕ κ ↦ ‖Sum.elim (⇑f) (⇑g) x‖ ^ (2 : ℝ≥0∞).toReal) hf hg

private lemma memℓp_comp_inl {ι κ : Type*} (h : lp (fun _ : ι ⊕ κ ↦ ℝ) 2) :
    Memℓp (fun i : ι ↦ h (Sum.inl i)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hh := (lp.memℓp h).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hh.comp_injective Sum.inl_injective

private lemma memℓp_comp_inr {ι κ : Type*} (h : lp (fun _ : ι ⊕ κ ↦ ℝ) 2) :
    Memℓp (fun k : κ ↦ h (Sum.inr k)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hh := (lp.memℓp h).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact hh.comp_injective Sum.inr_injective

private lemma lp_norm_sq_eq_tsum {ι : Type*} (f : lp (fun _ : ι ↦ ℝ) 2) :
    ‖f‖ ^ 2 = ∑' i : ι, ‖f i‖ ^ 2 := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  have hnn : 0 ≤ ∑' i : ι, ‖f i‖ ^ (2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  simp only [one_div, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    Real.rpow_two]

/-- Linear isometry equivalence between the $\ell_2$-product of two $\ell_2$ spaces and the
$\ell_2$ space on the disjoint union of their index types. -/
private noncomputable def prodLpEquivLpSum (ι κ : Type*) :
    WithLp 2 (lp (fun _ : ι ↦ ℝ) 2 × lp (fun _ : κ ↦ ℝ) 2) ≃ₗᵢ[ℝ]
      lp (fun _ : ι ⊕ κ ↦ ℝ) 2 where
  toFun p := ⟨Sum.elim (⇑p.fst) (⇑p.snd), memℓp_sum_elim p.fst p.snd⟩
  invFun h := WithLp.toLp 2 (⟨fun i ↦ h (Sum.inl i), memℓp_comp_inl h⟩,
    ⟨fun k ↦ h (Sum.inr k), memℓp_comp_inr h⟩)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext <;> rfl
  right_inv h := by
    ext x
    cases x <;> rfl
  map_add' p q := by
    ext x
    cases x <;> rfl
  map_smul' c p := by
    ext x
    cases x <;> rfl
  norm_map' p := by
    let q : lp (fun _ : ι ⊕ κ ↦ ℝ) 2 :=
      ⟨Sum.elim (⇑p.fst) (⇑p.snd), memℓp_sum_elim p.fst p.snd⟩
    have hsq : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
      have hf : Summable (fun i : ι ↦ ‖p.fst i‖ ^ 2) := by
        simpa [Real.rpow_two] using
          (lp.memℓp p.fst).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have hg : Summable (fun k : κ ↦ ‖p.snd k‖ ^ 2) := by
        simpa [Real.rpow_two] using
          (lp.memℓp p.snd).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      exact Summable.tsum_sum (f := fun x : ι ⊕ κ ↦ ‖q x‖ ^ 2) hf hg
    change ‖q‖ = ‖p‖
    nlinarith [norm_nonneg p, norm_nonneg q]

/-- Linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] lp (fun _ : Unit ↦ ℝ) 2`. -/
private noncomputable def realEquivLpUnit : ℝ ≃ₗᵢ[ℝ] lp (fun _ : Unit ↦ ℝ) 2 where
  toFun r := ⟨fun _ ↦ r, Memℓp.all _⟩
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := by ext ⟨⟩; rfl
  map_add' _ _ := by ext ⟨⟩; rfl
  map_smul' _ _ := by ext ⟨⟩; rfl
  norm_map' r := by
    let q : lp (fun _ : Unit ↦ ℝ) 2 := ⟨fun _ ↦ r, Memℓp.all _⟩
    have hsq : ‖q‖ ^ 2 = ‖r‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum, tsum_fintype]
      simp [q]
    change ‖q‖ = ‖r‖
    nlinarith [norm_nonneg r, norm_nonneg q]

/-- Coordinate equivalence between `L2Index (a : ℕ∞)` and `Fin a`. -/
private def l2IndexFinEquiv (a : ℕ) : L2Index (a : ℕ∞) ≃ Fin a where
  toFun x := ⟨x.1, Nat.cast_lt.mp x.2⟩
  invFun i := ⟨i.1, Nat.cast_lt.mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate equivalence between `L2Index ⊤` and `ℕ`. -/
private def l2IndexTopEquiv : L2Index ⊤ ≃ ℕ where
  toFun x := x.1
  invFun n := ⟨n, ENat.natCast_lt_top n⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For finite `a : ℕ`, `L2Space (a : ℕ∞)` is linearly isometric to `EuclideanSpace ℝ (Fin a)`. -/
noncomputable def l2SpaceFinEquiv (a : ℕ) :
    L2Space (a : ℕ∞) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin a) :=
  (lpCongrLeft (l2IndexFinEquiv a)).trans (lpPiLpₗᵢ (fun _ : Fin a ↦ ℝ) ℝ)

/-- For `m = ⊤`, `L2Space ⊤` is linearly isometric to `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def l2SpaceTopEquiv : L2Space ⊤ ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lpCongrLeft l2IndexTopEquiv

private def natSumNatEquivNat : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun n ↦ 2 * n) (fun n ↦ 2 * n + 1)
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n => simp [Nat.mul_add_div]
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp [h, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
    · have h1 : n % 2 = 1 := by omega
      simp [h]; omega

private def finSumNatEquivNat (a : ℕ) : Fin a ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun i ↦ i.1) (fun n ↦ a + n)
  invFun n := if h : n < a then Sum.inl ⟨n, h⟩ else Sum.inr (n - a)
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr n => simp
  right_inv n := by
    by_cases h : n < a
    · simp [h]
    · simp [h]; omega

private def unitSumNatEquivNat : Unit ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun _ ↦ 0) (fun n ↦ n + 1)
  invFun n := match n with
    | 0 => Sum.inl ()
    | k + 1 => Sum.inr k
  left_inv x := by cases x <;> rfl
  right_inv n := by cases n <;> rfl

/-- Index bijection `(L2Index a ⊕ L2Index b) ⊕ Unit ≃ L2Index (a + b + 1)` valid for all finite or
infinite dimensions `a, b : ℕ∞`. -/
private def l2IndexAddOneEquiv (a b : ℕ∞) :
    (L2Index a ⊕ L2Index b) ⊕ Unit ≃ L2Index (a + b + 1) := by
  cases a with
  | top =>
    cases b with
    | top =>
      have htop : (⊤ : ℕ∞) + ⊤ + 1 = ⊤ := by simp
      rw [htop]
      exact (((Equiv.sumCongr l2IndexTopEquiv l2IndexTopEquiv).trans natSumNatEquivNat).sumCongr
        (Equiv.refl Unit)).trans ((Equiv.sumComm ℕ Unit).trans
          (unitSumNatEquivNat.trans l2IndexTopEquiv.symm))
    | coe k =>
      have htop : (⊤ : ℕ∞) + (k : ℕ∞) + 1 = ⊤ := by simp
      rw [htop]
      exact (((Equiv.sumCongr l2IndexTopEquiv (l2IndexFinEquiv k)).trans
        ((Equiv.sumComm ℕ (Fin k)).trans (finSumNatEquivNat k))).sumCongr
        (Equiv.refl Unit)).trans ((Equiv.sumComm ℕ Unit).trans
          (unitSumNatEquivNat.trans l2IndexTopEquiv.symm))
  | coe m =>
    cases b with
    | top =>
      have htop : (m : ℕ∞) + ⊤ + 1 = ⊤ := by simp
      rw [htop]
      exact (((Equiv.sumCongr (l2IndexFinEquiv m) l2IndexTopEquiv).trans
        (finSumNatEquivNat m)).sumCongr (Equiv.refl Unit)).trans
        ((Equiv.sumComm ℕ Unit).trans (unitSumNatEquivNat.trans l2IndexTopEquiv.symm))
    | coe k =>
      have hfin : (m : ℕ∞) + (k : ℕ∞) + 1 = ((m + k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      rw [hfin]
      exact (((Equiv.sumCongr (l2IndexFinEquiv m) (l2IndexFinEquiv k)).trans
        finSumFinEquiv).sumCongr (Equiv.equivPUnit (Fin 1)).symm).trans
        (finSumFinEquiv.trans (l2IndexFinEquiv (m + k + 1)).symm)

/-- Linear isometry equivalence between the $\ell_2$-direct sum
$\ell_2^a \oplus_2 \ell_2^b \oplus_2 \mathbb{R}$ and $\ell_2^{a+b+1}$, valid for all finite or
infinite $a, b \in \mathbb{N} \cup \{\infty\}$. -/
noncomputable def l2SpaceAddOneEquiv (a b : ℕ∞) :
    WithLp 2 (WithLp 2 (L2Space a × L2Space b) × ℝ) ≃ₗᵢ[ℝ] L2Space (a + b + 1) :=
  ((LinearIsometryEquiv.withLpProdCongr (p := 2) (prodLpEquivLpSum (L2Index a) (L2Index b))
    realEquivLpUnit).trans
    (prodLpEquivLpSum (L2Index a ⊕ L2Index b) Unit)).trans
    (lpCongrLeft (l2IndexAddOneEquiv a b))

private lemma memℓp_extend_zero (m : ℕ∞) (f : L2Space m) :
    Memℓp (fun n : ℕ ↦ if h : (n : ℕ∞) < m then f ⟨n, h⟩ else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [← Function.Injective.summable_iff Subtype.val_injective (fun n hn ↦ ?_)]
  · exact hf.congr fun ⟨k, hk⟩ ↦ by simp [hk]
  · have hlt : ¬ ((n : ℕ∞) < m) := fun h ↦ hn ⟨⟨n, h⟩, rfl⟩
    simp [hlt]

/-- Canonical linear isometry embedding $\ell_2^m \hookrightarrow \ell_2^\infty$ by zero-padding. -/
noncomputable def l2SpaceToEll2 (m : ℕ∞) : L2Space m →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun f := ⟨fun n ↦ if h : (n : ℕ∞) < m then f ⟨n, h⟩ else 0, memℓp_extend_zero m f⟩
  map_add' f g := by
    ext n
    change (if h : (n : ℕ∞) < m then (f + g) ⟨n, h⟩ else 0) =
      (if h : (n : ℕ∞) < m then f ⟨n, h⟩ else 0) + (if h : (n : ℕ∞) < m then g ⟨n, h⟩ else 0)
    by_cases h : (n : ℕ∞) < m <;> simp [h]
  map_smul' c f := by
    ext n
    change (if h : (n : ℕ∞) < m then (c • f) ⟨n, h⟩ else 0) =
      c * (if h : (n : ℕ∞) < m then f ⟨n, h⟩ else 0)
    by_cases h : (n : ℕ∞) < m <;> simp [h]
  norm_map' f := by
    let q : lp (fun _ : ℕ ↦ ℝ) 2 :=
      ⟨fun n ↦ if h : (n : ℕ∞) < m then f ⟨n, h⟩ else 0, memℓp_extend_zero m f⟩
    have hsq : ‖q‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
      have hts := Subtype.val_injective.tsum_eq (g := (Subtype.val : L2Index m → ℕ))
        (f := fun n : ℕ ↦ ‖q n‖ ^ 2) (fun n hn ↦ by
          by_contra hnot
          have hlt : ¬ ((n : ℕ∞) < m) := fun h ↦ hnot ⟨⟨n, h⟩, rfl⟩
          exact hn (by simp [q, hlt]))
      rw [← hts]
      congr 1; ext ⟨k, hk⟩
      simp [q, hk]
    change ‖q‖ = ‖f‖
    nlinarith [norm_nonneg f, norm_nonneg q]

/-! ### Non-contracting maps, $\alpha$-covers, external extensions, and optimal distortion -/

/-- A map $f : X \to Y$ between pseudometric spaces is *non-contracting* if
$d_X(x, y) \le d_Y(f(x), f(y))$ for all $x, y \in X$. -/
def IsNonContracting {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∀ x y : X, dist x y ≤ dist (f x) (f y)

theorem isNonContracting_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : IsNonContracting f = ∀ x y : X, dist x y ≤ dist (f x) (f y) := by
  rfl

@[simp]
theorem isNonContracting_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} : IsNonContracting f ↔ ∀ x y : X, dist x y ≤ dist (f x) (f y) := by
  rfl

/-- A non-contracting map with Lipschitz constant at most $D$ has bi-Lipschitz distortion at most
$D$. -/
theorem IsNonContracting.isBiLipschitzDistortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {D : ℝ} (hnc : IsNonContracting f)
    (hlip : ∀ x y : X, dist (f x) (f y) ≤ D * dist x y) :
    Metric.IsBiLipschitzDistortion D f := by
  rw [Metric.isBiLipschitzDistortion_iff]
  refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
  simpa using ⟨hnc x y, hlip x y⟩

/-- A subset $A' \subseteq A$ of a metric space is an *$\alpha$-cover for $A$ with respect to $B$*
if every $a \in A$ has some $a' \in A'$ with $d(a', B) \le d(a, B)$ and
$d(a, a') \le \alpha d(a, B)$, and distinct points $a_1', a_2' \in A'$ satisfy
$d(a_1', a_2') \ge \alpha \min(d(a_1', B), d(a_2', B))$. -/
def IsAlphaCover {X : Type*} [PseudoMetricSpace X] (α : ℝ) (A B A' : Set X) : Prop :=
  A' ⊆ A ∧
  (∀ a ∈ A, ∃ a' ∈ A', Metric.infDist a' B ≤ Metric.infDist a B ∧
    dist a a' ≤ α * Metric.infDist a B) ∧
  (∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≠ a₂ →
    α * min (Metric.infDist a₁ B) (Metric.infDist a₂ B) ≤ dist a₁ a₂)

theorem isAlphaCover_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (A B A' : Set X) :
    IsAlphaCover α A B A' =
      (A' ⊆ A ∧
      (∀ a ∈ A, ∃ a' ∈ A', Metric.infDist a' B ≤ Metric.infDist a B ∧
        dist a a' ≤ α * Metric.infDist a B) ∧
      (∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≠ a₂ →
        α * min (Metric.infDist a₁ B) (Metric.infDist a₂ B) ≤ dist a₁ a₂)) := by
  rfl

@[simp]
theorem isAlphaCover_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {A B A' : Set X} :
    IsAlphaCover α A B A' ↔
      A' ⊆ A ∧
      (∀ a ∈ A, ∃ a' ∈ A', Metric.infDist a' B ≤ Metric.infDist a B ∧
        dist a a' ≤ α * Metric.infDist a B) ∧
      (∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁ ≠ a₂ →
        α * min (Metric.infDist a₁ B) (Metric.infDist a₂ B) ≤ dist a₁ a₂) := by
  rfl

/-- A pair of maps $(f_1, f_2)$ from ambient spaces $U, V$ into $W$ is an *external extension* of
$f : A \to V$ ($A \subseteq U$) with distortion $D$ if both $f_1$ and $f_2$ have bi-Lipschitz
distortion at most $D$ and $f_1(a) = f_2(f(a))$ for every $a \in A$. -/
def IsExternalExtension {U V W : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    [PseudoMetricSpace W] (A : Set U) (f : A → V) (D : ℝ) (f₁ : U → W) (f₂ : V → W) : Prop :=
  Metric.IsBiLipschitzDistortion D f₁ ∧ Metric.IsBiLipschitzDistortion D f₂ ∧
    ∀ a : A, f₁ a.1 = f₂ (f a)

theorem isExternalExtension_def {U V W : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    [PseudoMetricSpace W] (A : Set U) (f : A → V) (D : ℝ) (f₁ : U → W) (f₂ : V → W) :
    IsExternalExtension A f D f₁ f₂ =
      (Metric.IsBiLipschitzDistortion D f₁ ∧ Metric.IsBiLipschitzDistortion D f₂ ∧
        ∀ a : A, f₁ a.1 = f₂ (f a)) := by
  rfl

@[simp]
theorem isExternalExtension_iff {U V W : Type*} [PseudoMetricSpace U] [PseudoMetricSpace V]
    [PseudoMetricSpace W] {A : Set U} {f : A → V} {D : ℝ} {f₁ : U → W} {f₂ : V → W} :
    IsExternalExtension A f D f₁ f₂ ↔
      Metric.IsBiLipschitzDistortion D f₁ ∧ Metric.IsBiLipschitzDistortion D f₂ ∧
        ∀ a : A, f₁ a.1 = f₂ (f a) := by
  rfl

/-- The minimal universal distortion $\mathcal{D}(D_A, D_B) \in [0, \infty]$ such that every
metric space $X = A \cup B$ (in `Type 0`) whose subspaces $A$ and $B$ embed into $\ell_2^\infty$
with distortions $D_A$ and $D_B$ embeds into $\ell_2^\infty$ with distortion at most $D$. -/
noncomputable def unionEuclideanDistortion (D_A D_B : ℝ) : ℝ≥0∞ :=
  ⨆ (X : Type) (_ : MetricSpace X) (A : Set X) (B : Set X) (_ : A ∪ B = Set.univ)
    (_ : ∃ f : A → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_A f)
    (_ : ∃ g : B → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_B g),
    ⨅ (D : ℝ≥0) (_ : ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion (D : ℝ) h),
      (D : ℝ≥0∞)

theorem unionEuclideanDistortion_def (D_A D_B : ℝ) :
    unionEuclideanDistortion D_A D_B =
      ⨆ (X : Type) (_ : MetricSpace X) (A : Set X) (B : Set X) (_ : A ∪ B = Set.univ)
        (_ : ∃ f : A → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_A f)
        (_ : ∃ g : B → lp (fun _ : ℕ ↦ ℝ) 2, Metric.IsBiLipschitzDistortion D_B g),
        ⨅ (D : ℝ≥0) (_ : ∃ h : X → lp (fun _ : ℕ ↦ ℝ) 2,
          Metric.IsBiLipschitzDistortion (D : ℝ) h), (D : ℝ≥0∞) := by
  rfl

end

end Papers.arxiv_1602_08426
