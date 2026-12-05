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

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology

/-!
# Newton Polyhedra at Infinity and Khovanskii Non-Degeneracy

This module formalizes under standard Lean axioms the polyhedral and toric non-degeneracy
infrastructure from the second half of Section 4 of Do Sang Kim, Tien-Son Pham, and Nguyen Van
Tuyen, *"On the existence of Pareto solutions for polynomial vector optimization problems"*
(`arXiv:1611.07108`, lines 712–748):

1. **Newton Polyhedra at Infinity and Convenience**:
   `newtonPolyhedronInf` defines $\mathcal{N}(p) = \mathrm{conv}(\mathrm{supp}(p) \cup \{0\})$ for
   $p \in \mathbb{R}[X_0, \ldots, X_{n-1}]$, `IsConvenientPoly` characterizes convenience via axis
   monomials (`isConvenientPoly_iff_exists_axis_monomial`), and `systemNewtonPolyhedronInf` /
   `IsConvenientSystem` extend both constructions to polynomial maps $p : \mathbb{R}^n \to
   \mathbb{R}^m$ via the Minkowski sum $\mathcal{N}(p_1) + \cdots + \mathcal{N}(p_m)$.
2. **Polytope Faces, Newton Boundaries at Infinity, and Minkowski-Sum Face Decomposition**:
   `IsPolytopeFace` models nonempty exposed faces of polytopes in $\mathbb{R}^n$, with weight-vector
   maximizer and vertex-hull characterizations (`IsPolytopeFace.exists_weight_eq_sSup`,
   `IsPolytopeFace.eq_convexHull_inter`).
   `existsUnique_face_decomposition_systemNewtonPolyhedronInf` proves the unique Minkowski-sum face
   decomposition $\Delta = \Delta_1 + \cdots + \Delta_m$ (Đinh–Hà–Phạm, 2012, Lemma 2.1), yielding
   `systemFaceComponent`.
3. **Principal Parts at Infinity and Khovanskii Non-Degeneracy**:
   `principalPartInf`, `systemPrincipalPartInf`, `toricJacobianMatrix`, and
   `IsKhovanskiiNondegenerateInf` formalize $f_\Delta$ and the full-row-rank condition on the
   $m \times n$ toric Jacobian $(x_j \partial_{x_j} f_{i, \Delta_i}(x))$ along
   $(\mathbb{R} \setminus \{0\})^n \cap f_\Delta^{-1}(0)$, along with linear-independence
   equivalences.
4. **Non-Vacuity and Sharpness Witnesses**:
   `exists_convenient_khovanskiiNondegenerateInf_nonempty_torus_zero` ($x_0^2 - x_1^2$) and
   `exists_not_isKhovanskiiNondegenerateInf_convenient` ($(x_0 - x_1)^2$).

## Main declarations

* `Papers.arxiv_1611_07108.newtonPolyhedronInf`,
  `Papers.arxiv_1611_07108.IsConvenientPoly`,
  `Papers.arxiv_1611_07108.isConvenientPoly_iff_exists_axis_monomial`
* `Papers.arxiv_1611_07108.IsConvenientSystem`,
  `Papers.arxiv_1611_07108.systemNewtonPolyhedronInf`,
  `Papers.arxiv_1611_07108.systemNewtonPolyhedronInf_eq_convexHull`
* `Papers.arxiv_1611_07108.IsPolytopeFace`,
  `Papers.arxiv_1611_07108.newtonBoundaryInf`,
  `Papers.arxiv_1611_07108.systemNewtonBoundaryInf`,
  `Papers.arxiv_1611_07108.existsUnique_face_decomposition_systemNewtonPolyhedronInf`,
  `Papers.arxiv_1611_07108.systemFaceComponent`
* `Papers.arxiv_1611_07108.principalPartInf`,
  `Papers.arxiv_1611_07108.systemPrincipalPartInf`,
  `Papers.arxiv_1611_07108.toricJacobianMatrix`,
  `Papers.arxiv_1611_07108.IsKhovanskiiNondegenerateInf`
* `Papers.arxiv_1611_07108.exists_convenient_khovanskiiNondegenerateInf_nonempty_torus_zero`,
  `Papers.arxiv_1611_07108.exists_not_isKhovanskiiNondegenerateInf_convenient`

## Source correspondence

* `MAPR-D-17-00181_R2.tex`, Section 4, lines 712–723:
  `newtonPolyhedronInf`, `IsConvenientPoly`, `newtonBoundaryInf`, `principalPartInf`,
  `IsConvenientSystem`, `systemNewtonPolyhedronInf`, `systemNewtonBoundaryInf`,
  `existsUnique_face_decomposition_systemNewtonPolyhedronInf`, `systemFaceComponent`,
  `systemPrincipalPartInf`.
* Section 4, Definition 4.1 (lines 724–734): `toricJacobianMatrix`,
  `IsKhovanskiiNondegenerateInf`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_1611_07108

/-! ### 1. Newton Polyhedra at Infinity and Convenience -/

/-- The *Newton polyhedron at infinity*
`\mathcal{N}(p) = \mathrm{conv}(\mathrm{supp}(p) \cup \{0\})` of a multivariate polynomial
`p : MvPolynomial (Fin n) ℝ` in `ℝ^n`. -/
def newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (p.exponentSupport ∪ {0})

/-- Explicit defining formula for `newtonPolyhedronInf`. -/
theorem newtonPolyhedronInf_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    newtonPolyhedronInf p = convexHull ℝ (p.exponentSupport ∪ {0}) := rfl

/-- The origin `0` always belongs to `newtonPolyhedronInf p`. -/
theorem zero_mem_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ newtonPolyhedronInf p :=
  subset_convexHull ℝ (p.exponentSupport ∪ {0}) (Or.inr (mem_singleton 0))

/-- The Newton polyhedron at infinity `newtonPolyhedronInf p` is always nonempty. -/
theorem nonempty_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (newtonPolyhedronInf p).Nonempty :=
  ⟨0, zero_mem_newtonPolyhedronInf p⟩

/-- The real exponent support of `p` is contained in `newtonPolyhedronInf p`. -/
theorem exponentSupport_subset_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p.exponentSupport ⊆ newtonPolyhedronInf p :=
  Subset.trans subset_union_left (subset_convexHull ℝ (p.exponentSupport ∪ {0}))

/-- For every `u ∈ p.support`, `MvPolynomial.exponentCast u` belongs to `newtonPolyhedronInf p`. -/
theorem exponentCast_mem_newtonPolyhedronInf {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {u : Fin n →₀ ℕ} (hu : u ∈ p.support) :
    MvPolynomial.exponentCast u ∈ newtonPolyhedronInf p :=
  exponentSupport_subset_newtonPolyhedronInf p
    (MvPolynomial.exponentCast_mem_exponentSupport_iff.mpr hu)

/-- The Newton polytope `p.newtonPolytope` is contained in `newtonPolyhedronInf p`. -/
theorem newtonPolytope_subset_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p.newtonPolytope ⊆ newtonPolyhedronInf p :=
  convexHull_mono subset_union_left

/-- The generating set `p.exponentSupport ∪ {0}` of `newtonPolyhedronInf p` is finite. -/
theorem finite_exponentSupport_union_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    (p.exponentSupport ∪ {0}).Finite :=
  p.finite_exponentSupport.union (finite_singleton 0)

/-- The Newton polyhedron at infinity `newtonPolyhedronInf p` is convex over `ℝ`. -/
theorem convex_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Convex ℝ (newtonPolyhedronInf p) :=
  convex_convexHull ℝ (p.exponentSupport ∪ {0})

/-- The Newton polyhedron at infinity `newtonPolyhedronInf p` is compact in `Fin n → ℝ`. -/
theorem isCompact_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsCompact (newtonPolyhedronInf p) :=
  (finite_exponentSupport_union_zero p).isCompact_convexHull ℝ

/-- The Newton polyhedron at infinity `newtonPolyhedronInf p` is closed in `Fin n → ℝ`. -/
theorem isClosed_newtonPolyhedronInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsClosed (newtonPolyhedronInf p) :=
  (isCompact_newtonPolyhedronInf p).isClosed

/-- Every vector in `newtonPolyhedronInf p` has nonnegative coordinates. -/
theorem nonneg_of_mem_newtonPolyhedronInf {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : x ∈ newtonPolyhedronInf p) (j : Fin n) :
    0 ≤ x j := by
  have hconv : Convex ℝ {y : Fin n → ℝ | 0 ≤ y j} := fun _ ha _ hb _ _ hs ht _ ↦
    add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  refine convexHull_min ?_ hconv hx
  rintro y (⟨u, _, rfl⟩ | rfl)
  · exact MvPolynomial.exponentCast_nonneg u j
  · exact le_rfl (a := (0 : ℝ))

/-- For every `x ∈ newtonPolyhedronInf p`, the coordinate sum is at most `p.totalDegree`. -/
theorem sum_le_totalDegree_of_mem_newtonPolyhedronInf {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} (hx : x ∈ newtonPolyhedronInf p) :
    ∑ j : Fin n, x j ≤ (p.totalDegree : ℝ) := by
  have hconv : Convex ℝ {y : Fin n → ℝ | ∑ j : Fin n, y j ≤ (p.totalDegree : ℝ)} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at ha hb ⊢
    calc
      s * ∑ j : Fin n, a j + t * ∑ j : Fin n, b j
          ≤ s * (p.totalDegree : ℝ) + t * (p.totalDegree : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = (s + t) * (p.totalDegree : ℝ) := by ring
      _ = (p.totalDegree : ℝ) := by rw [hst, one_mul]
  refine convexHull_min ?_ hconv hx
  rintro y (hy | rfl)
  · exact MvPolynomial.sum_le_totalDegree_of_mem_newtonPolytope (p.subset_newtonPolytope hy)
  · simp

/-- The Newton polyhedron at infinity of `0` is `{0}`. -/
@[simp, grind =] theorem newtonPolyhedronInf_zero {n : ℕ} :
    newtonPolyhedronInf (0 : MvPolynomial (Fin n) ℝ) = {0} := by
  simp [newtonPolyhedronInf]

/-- The Newton polyhedron at infinity of any constant polynomial `C c` is `{0}`. -/
theorem newtonPolyhedronInf_C {n : ℕ} (c : ℝ) :
    newtonPolyhedronInf (MvPolynomial.C c : MvPolynomial (Fin n) ℝ) = {0} := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [newtonPolyhedronInf, MvPolynomial.exponentSupport_C_of_ne_zero hc, union_self,
      convexHull_singleton]

/-- A polynomial `p : MvPolynomial (Fin n) ℝ` is *convenient* if its Newton polyhedron at infinity
intersects each coordinate axis in a point distinct from the origin. -/
def IsConvenientPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ j : Fin n, ∃ t : ℝ, t ≠ 0 ∧ Pi.single j t ∈ newtonPolyhedronInf p

/-- Explicit defining formula for `IsConvenientPoly`. -/
theorem isConvenientPoly_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsConvenientPoly p = ∀ j : Fin n, ∃ t : ℝ, t ≠ 0 ∧ Pi.single j t ∈ newtonPolyhedronInf p :=
  rfl

/-- Unfolding characterization of `IsConvenientPoly`. -/
@[simp, grind =] theorem isConvenientPoly_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsConvenientPoly p ↔ ∀ j : Fin n, ∃ t : ℝ, t ≠ 0 ∧ Pi.single j t ∈ newtonPolyhedronInf p :=
  Iff.rfl

/-- Algebraic characterization of convenience: `p` is convenient if and only if for each variable
`j : Fin n`, `p` contains a pure positive-power axis monomial `X_j^k` (`0 < k`). -/
theorem isConvenientPoly_iff_exists_axis_monomial {n : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    IsConvenientPoly p ↔ ∀ j : Fin n, ∃ k : ℕ, 0 < k ∧ Finsupp.single j k ∈ p.support := by
  constructor
  · intro hp j
    obtain ⟨t, ht_ne, ht_mem⟩ := hp j
    have ht_nonneg : 0 ≤ t := by
      simpa using nonneg_of_mem_newtonPolyhedronInf ht_mem j
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nonneg ht_ne.symm
    by_contra! hno
    let D : ℝ := (p.totalDegree : ℝ)
    have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
    let H : Set (Fin n → ℝ) := {y | y j ≤ D * ∑ l ∈ Finset.univ.erase j, y l}
    have hH_conv : Convex ℝ H := by
      intro a ha b hb s r hs hr _
      simp only [H, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at ha hb ⊢
      calc
        s * a j + r * b j
            ≤ s * (D * ∑ l ∈ Finset.univ.erase j, a l) +
                r * (D * ∑ l ∈ Finset.univ.erase j, b l) :=
          add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb hr)
        _ = D * (s * ∑ l ∈ Finset.univ.erase j, a l +
              r * ∑ l ∈ Finset.univ.erase j, b l) := by ring
    have hsub : p.exponentSupport ∪ {0} ⊆ H := by
      rintro y (⟨u, hu, rfl⟩ | rfl)
      · simp only [H, Set.mem_ofPred_eq, MvPolynomial.exponentCast_apply]
        by_cases huj : u j = 0
        · rw [huj, Nat.cast_zero]
          exact mul_nonneg hD_nonneg (Finset.sum_nonneg fun l _ ↦ Nat.cast_nonneg (u l))
        · have huj_pos : 0 < u j := Nat.pos_of_ne_zero huj
          have hne_single : u ≠ Finsupp.single j (u j) := fun heq ↦
            hno (u j) huj_pos (heq ▸ hu)
          have hex_other : ∃ l : Fin n, l ≠ j ∧ u l ≠ 0 := by
            by_contra! hall
            apply hne_single
            ext l
            by_cases hlj : l = j
            · subst hlj; simp
            · rw [hall l hlj, Finsupp.single_apply, ite_eq_right (fun h ↦ hlj h.symm)]
          obtain ⟨l₀, hl₀_ne, hl₀_nz⟩ := hex_other
          have hl₀_mem : l₀ ∈ Finset.univ.erase j :=
            Finset.mem_erase.mpr ⟨hl₀_ne, Finset.mem_univ l₀⟩
          have hone_le : (1 : ℝ) ≤ ∑ l ∈ Finset.univ.erase j, (u l : ℝ) := by
            have h1 : (1 : ℝ) ≤ (u l₀ : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl₀_nz
            exact h1.trans (Finset.single_le_sum (fun l _ ↦ Nat.cast_nonneg (u l)) hl₀_mem)
          have huj_le_D : (u j : ℝ) ≤ D := by
            have hsum_le := MvPolynomial.sum_le_totalDegree_of_mem_newtonPolytope
              (MvPolynomial.exponentCast_mem_newtonPolytope hu)
            have hle_sum : (u j : ℝ) ≤ ∑ l : Fin n, (u l : ℝ) :=
              Finset.single_le_sum (fun l _ ↦ Nat.cast_nonneg (u l)) (Finset.mem_univ j)
            exact hle_sum.trans hsum_le
          calc
            (u j : ℝ) ≤ D := huj_le_D
            _ = D * 1 := (mul_one D).symm
            _ ≤ D * ∑ l ∈ Finset.univ.erase j, (u l : ℝ) :=
              mul_le_mul_of_nonneg_left hone_le hD_nonneg
      · simp [H]
    have htH : Pi.single j t ∈ H := convexHull_min hsub hH_conv ht_mem
    have ht_le_zero : t ≤ 0 := by
      have hsum0 : ∑ l ∈ Finset.univ.erase j, (Pi.single j t : Fin n → ℝ) l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl) _
      simpa [H, hsum0] using htH
    exact (not_le_of_gt ht_pos) ht_le_zero
  · intro hp j
    obtain ⟨k, hk_pos, hk_mem⟩ := hp j
    refine ⟨(k : ℝ), Nat.cast_ne_zero.mpr hk_pos.ne', ?_⟩
    rw [← MvPolynomial.exponentCast_single]
    exact exponentCast_mem_newtonPolyhedronInf hk_mem

/-- A polynomial map `p : Fin m → MvPolynomial (Fin n) ℝ` is *convenient* if every component `p i`
is convenient. -/
def IsConvenientSystem {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, IsConvenientPoly (p i)

/-- Explicit defining formula for `IsConvenientSystem`. -/
theorem isConvenientSystem_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsConvenientSystem p = ∀ i : Fin m, IsConvenientPoly (p i) := rfl

/-- Unfolding characterization of `IsConvenientSystem`. -/
@[simp, grind =] theorem isConvenientSystem_iff {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} :
    IsConvenientSystem p ↔ ∀ i : Fin m, IsConvenientPoly (p i) := Iff.rfl

/-- Componentwise axis-monomial characterization of `IsConvenientSystem`. -/
theorem isConvenientSystem_iff_exists_axis_monomial {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} :
    IsConvenientSystem p ↔
      ∀ (i : Fin m) (j : Fin n), ∃ k : ℕ, 0 < k ∧ Finsupp.single j k ∈ (p i).support :=
  forall_congr' fun _ ↦ isConvenientPoly_iff_exists_axis_monomial

/-- The *system Newton polyhedron at infinity* `\mathcal{N}(p) = \mathcal{N}(p_1) + \cdots +
\mathcal{N}(p_m)` of a polynomial map `p : Fin m → MvPolynomial (Fin n) ℝ`, defined as the
Minkowski sum of the component Newton polyhedra at infinity. -/
def systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ newtonPolyhedronInf (p i)) ∧ u = ∑ i, κ i}

/-- Explicit defining formula for `systemNewtonPolyhedronInf`. -/
theorem systemNewtonPolyhedronInf_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    systemNewtonPolyhedronInf p =
      {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ newtonPolyhedronInf (p i)) ∧ u = ∑ i, κ i} :=
  rfl

/-- Membership characterization for `systemNewtonPolyhedronInf`. -/
@[simp, grind =] theorem mem_systemNewtonPolyhedronInf_iff {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {u : Fin n → ℝ} :
    u ∈ systemNewtonPolyhedronInf p ↔
      ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ newtonPolyhedronInf (p i)) ∧ u = ∑ i, κ i :=
  Iff.rfl

/-- The origin `0` belongs to `systemNewtonPolyhedronInf p`. -/
theorem zero_mem_systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    (0 : Fin n → ℝ) ∈ systemNewtonPolyhedronInf p :=
  ⟨fun _ ↦ 0, fun i ↦ zero_mem_newtonPolyhedronInf (p i), by simp⟩

/-- `systemNewtonPolyhedronInf p` is always nonempty. -/
theorem nonempty_systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    (systemNewtonPolyhedronInf p).Nonempty :=
  ⟨0, zero_mem_systemNewtonPolyhedronInf p⟩

/-- For `m = 0`, `systemNewtonPolyhedronInf p` is `{0}`. -/
@[simp] theorem systemNewtonPolyhedronInf_fin_zero {n : ℕ}
    (p : Fin 0 → MvPolynomial (Fin n) ℝ) :
    systemNewtonPolyhedronInf p = {0} := by
  ext u
  simp [systemNewtonPolyhedronInf]

/-- For `m = 1`, `systemNewtonPolyhedronInf p` agrees with `newtonPolyhedronInf (p 0)`. -/
@[simp] theorem systemNewtonPolyhedronInf_fin_one {n : ℕ}
    (p : Fin 1 → MvPolynomial (Fin n) ℝ) :
    systemNewtonPolyhedronInf p = newtonPolyhedronInf (p 0) := by
  ext u
  simp only [mem_systemNewtonPolyhedronInf_iff, Fin.sum_univ_one]
  exact ⟨fun ⟨κ, hκ, hu⟩ ↦ hu ▸ hκ 0,
    fun hu ↦ ⟨fun _ ↦ u, fun i ↦ Fin.fin_one_eq_zero i ▸ hu, rfl⟩⟩

/-- `systemNewtonPolyhedronInf p` is convex over `ℝ`. -/
theorem convex_systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    Convex ℝ (systemNewtonPolyhedronInf p) := by
  rintro u₁ ⟨κ₁, hκ₁, rfl⟩ u₂ ⟨κ₂, hκ₂, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a • κ₁ i + b • κ₂ i,
    fun i ↦ (convex_newtonPolyhedronInf (p i)) (hκ₁ i) (hκ₂ i) ha hb hab, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]

/-- `systemNewtonPolyhedronInf p` is compact in `Fin n → ℝ`. -/
theorem isCompact_systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsCompact (systemNewtonPolyhedronInf p) := by
  have hpi : IsCompact (Set.pi univ fun i : Fin m ↦ newtonPolyhedronInf (p i)) :=
    isCompact_univ_pi fun i ↦ isCompact_newtonPolyhedronInf (p i)
  have hcont : Continuous (fun κ : Fin m → (Fin n → ℝ) ↦ ∑ i : Fin m, κ i) := by fun_prop
  have heq : systemNewtonPolyhedronInf p =
      (fun κ : Fin m → (Fin n → ℝ) ↦ ∑ i : Fin m, κ i) ''
        (Set.pi univ fun i : Fin m ↦ newtonPolyhedronInf (p i)) := by
    ext u
    simp [systemNewtonPolyhedronInf, eq_comm]
  rw [heq]
  exact hpi.image hcont

/-- `systemNewtonPolyhedronInf p` is closed in `Fin n → ℝ`. -/
theorem isClosed_systemNewtonPolyhedronInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsClosed (systemNewtonPolyhedronInf p) :=
  (isCompact_systemNewtonPolyhedronInf p).isClosed

/-- Every vector in `systemNewtonPolyhedronInf p` has nonnegative coordinates. -/
theorem nonneg_of_mem_systemNewtonPolyhedronInf {n m : ℕ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {u : Fin n → ℝ} (hu : u ∈ systemNewtonPolyhedronInf p) (j : Fin n) :
    0 ≤ u j := by
  rcases hu with ⟨κ, hκ, rfl⟩
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ ↦ nonneg_of_mem_newtonPolyhedronInf (hκ i) j

/-- `systemNewtonPolyhedronInf p` equals the convex hull of the Minkowski sum of the finite
sets `(p i).exponentSupport ∪ {0}`. -/
theorem systemNewtonPolyhedronInf_eq_convexHull {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) :
    systemNewtonPolyhedronInf p =
      convexHull ℝ {u | ∃ κ : Fin m → (Fin n → ℝ),
        (∀ i, κ i ∈ (p i).exponentSupport ∪ {0}) ∧ u = ∑ i, κ i} := by
  classical
  let S : Set (Fin n → ℝ) :=
    {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ (p i).exponentSupport ∪ {0}) ∧ u = ∑ i, κ i}
  have hS_sub : S ⊆ systemNewtonPolyhedronInf p := by
    rintro u ⟨κ, hκ, rfl⟩
    exact ⟨κ, fun i ↦ subset_convexHull ℝ _ (hκ i), rfl⟩
  refine Subset.antisymm ?_ (convexHull_min hS_sub (convex_systemNewtonPolyhedronInf p))
  have hS_fin : S.Finite := by
    have hpi_fin : (Set.pi univ fun i : Fin m ↦ (p i).exponentSupport ∪ {0}).Finite :=
      Finite.pi fun i ↦ finite_exponentSupport_union_zero (p i)
    have heq : S = (fun κ : Fin m → (Fin n → ℝ) ↦ ∑ i : Fin m, κ i) ''
        (Set.pi univ fun i : Fin m ↦ (p i).exponentSupport ∪ {0}) := by
      ext u; simp [S, eq_comm]
    rw [heq]
    exact hpi_fin.image _
  have hext : (systemNewtonPolyhedronInf p).extremePoints ℝ ⊆ S := by
    rintro z hz
    rcases hz.1 with ⟨κ, hκ, rfl⟩
    refine ⟨κ, fun i₀ ↦ ?_, rfl⟩
    have hi₀_ext : κ i₀ ∈ (newtonPolyhedronInf (p i₀)).extremePoints ℝ := by
      refine ⟨hκ i₀, fun a ha b hb hmid ↦ ?_⟩
      rcases hmid with ⟨s, r, hs, hr, hsr, hcomb⟩
      let κa : Fin m → (Fin n → ℝ) := Function.update κ i₀ a
      let κb : Fin m → (Fin n → ℝ) := Function.update κ i₀ b
      have hza : (∑ i, κa i) ∈ systemNewtonPolyhedronInf p :=
        ⟨κa, fun i ↦ by
          by_cases h : i = i₀
          · subst h; simpa [κa] using ha
          · simpa [κa, h] using hκ i, rfl⟩
      have hzb : (∑ i, κb i) ∈ systemNewtonPolyhedronInf p :=
        ⟨κb, fun i ↦ by
          by_cases h : i = i₀
          · subst h; simpa [κb] using hb
          · simpa [κb, h] using hκ i, rfl⟩
      have hz_seg : (∑ i, κ i) ∈ openSegment ℝ (∑ i, κa i) (∑ i, κb i) := by
        refine ⟨s, r, hs, hr, hsr, ?_⟩
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : i = i₀
        · subst h; simpa [κa, κb] using hcomb
        · simp only [κa, κb, Function.update_of_ne h, ← add_smul, hsr, one_smul]
      have heq_sum : ∑ i, κa i = ∑ i, κ i := hz.2 hza hzb hz_seg
      have hrest : ∑ i ∈ Finset.univ.erase i₀, κa i = ∑ i ∈ Finset.univ.erase i₀, κ i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) a κ
      have h1 := Finset.add_sum_erase Finset.univ κa (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ κ (Finset.mem_univ i₀)
      simp only [κa, Function.update_self] at h1
      rw [heq_sum, hrest, ← h2] at h1
      exact add_right_cancel h1
    exact extremePoints_convexHull_subset hi₀_ext
  have hclos : closure (convexHull ℝ ((systemNewtonPolyhedronInf p).extremePoints ℝ)) ⊆
      convexHull ℝ S :=
    closure_minimal (convexHull_mono hext) (hS_fin.isCompact_convexHull ℝ).isClosed
  rwa [closure_convexHull_extremePoints (isCompact_systemNewtonPolyhedronInf p)
    (convex_systemNewtonPolyhedronInf p)] at hclos

/-! ### 2. Polytope Faces, Newton Boundaries, and Minkowski-Sum Face Decomposition -/

/-- A subset `Δ` of `P ⊆ ℝ^n` is a *polytope face* of `P` if `Δ` is nonempty and exposed in `P`. -/
def IsPolytopeFace {n : ℕ} (P Δ : Set (Fin n → ℝ)) : Prop :=
  Δ.Nonempty ∧ IsExposed ℝ P Δ

/-- Explicit defining formula for `IsPolytopeFace`. -/
theorem isPolytopeFace_def {n : ℕ} (P Δ : Set (Fin n → ℝ)) :
    IsPolytopeFace P Δ = (Δ.Nonempty ∧ IsExposed ℝ P Δ) := rfl

/-- Unfolding characterization of `IsPolytopeFace`. -/
@[simp, grind =] theorem isPolytopeFace_iff {n : ℕ} {P Δ : Set (Fin n → ℝ)} :
    IsPolytopeFace P Δ ↔ Δ.Nonempty ∧ IsExposed ℝ P Δ := Iff.rfl

/-- Every polytope face is nonempty. -/
theorem IsPolytopeFace.nonempty {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ) :
    Δ.Nonempty := h.1

/-- Every polytope face is an exposed subset. -/
theorem IsPolytopeFace.isExposed {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ) :
    IsExposed ℝ P Δ := h.2

/-- Every polytope face of `P` is contained in `P`. -/
theorem IsPolytopeFace.subset {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ) :
    Δ ⊆ P := h.2.subset

/-- Every polytope face of `P` is an extreme subset of `P`. -/
theorem IsPolytopeFace.isExtreme {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ) :
    IsExtreme ℝ P Δ := h.2.isExtreme

/-- Every polytope face of a convex set is convex. -/
theorem IsPolytopeFace.convex {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ)
    (hP : Convex ℝ P) : Convex ℝ Δ := h.2.convex hP

/-- Every polytope face of a compact set is compact. -/
theorem IsPolytopeFace.isCompact {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ)
    (hP : IsCompact P) : IsCompact Δ := h.2.isCompact hP

/-- Every polytope face of a closed set is closed. -/
theorem IsPolytopeFace.isClosed {n : ℕ} {P Δ : Set (Fin n → ℝ)} (h : IsPolytopeFace P Δ)
    (hP : IsClosed P) : IsClosed Δ := h.2.isClosed hP

/-- Every nonempty set `P` is a polytope face of itself. -/
theorem isPolytopeFace_self {n : ℕ} {P : Set (Fin n → ℝ)} (hP : P.Nonempty) :
    IsPolytopeFace P P :=
  ⟨hP, IsExposed.refl P⟩

/-- The exposed subset `{u ∈ P | ∀ v ∈ P, dotProduct w v ≤ dotProduct w u}` cut out on `P ⊆ ℝ^n`
by maximizing the inner product with a weight vector `w : Fin n → ℝ`. -/
def exposedMaxFace {n : ℕ} (P : Set (Fin n → ℝ)) (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {u ∈ P | ∀ v ∈ P, dotProduct w v ≤ dotProduct w u}

/-- Explicit defining formula for `exposedMaxFace`. -/
theorem exposedMaxFace_def {n : ℕ} (P : Set (Fin n → ℝ)) (w : Fin n → ℝ) :
    exposedMaxFace P w = {u ∈ P | ∀ v ∈ P, dotProduct w v ≤ dotProduct w u} := rfl

/-- Membership characterization for `exposedMaxFace`. -/
@[simp, grind =] theorem mem_exposedMaxFace_iff {n : ℕ} {P : Set (Fin n → ℝ)} {w u : Fin n → ℝ} :
    u ∈ exposedMaxFace P w ↔ u ∈ P ∧ ∀ v ∈ P, dotProduct w v ≤ dotProduct w u := Iff.rfl

private def dotProductCLM {n : ℕ} (w : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin n, w j • ContinuousLinearMap.proj j

private lemma dotProductCLM_apply {n : ℕ} (w u : Fin n → ℝ) :
    dotProductCLM w u = dotProduct w u := by
  simp [dotProductCLM, dotProduct]

/-- For any nonempty compact `P ⊆ ℝ^n` and any weight vector `w : Fin n → ℝ`,
`exposedMaxFace P w` is a polytope face of `P`. -/
theorem isPolytopeFace_exposedMaxFace {n : ℕ} {P : Set (Fin n → ℝ)} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) (w : Fin n → ℝ) :
    IsPolytopeFace P (exposedMaxFace P w) := by
  have hcont : ContinuousOn (dotProduct w) P :=
    (dotProductCLM w).continuous.continuousOn.congr fun u _ ↦ (dotProductCLM_apply w u).symm
  obtain ⟨u₀, hu₀P, hu₀_max⟩ := hP_comp.exists_isMaxOn hP_ne hcont
  refine ⟨⟨u₀, hu₀P, fun v hv ↦ hu₀_max hv⟩, ?_⟩
  intro _
  refine ⟨dotProductCLM w, ?_⟩
  ext u
  simp [exposedMaxFace, dotProductCLM_apply]

/-- Every polytope face `Δ` of `P ⊆ ℝ^n` is the set of maximizers of `dotProduct w` on `P` for
some weight vector `w : Fin n → ℝ`, attaining `sSup ((dotProduct w) '' P)`. -/
theorem IsPolytopeFace.exists_weight_eq_sSup {n : ℕ} {P Δ : Set (Fin n → ℝ)}
    (hΔ : IsPolytopeFace P Δ) :
    ∃ w : Fin n → ℝ, Δ = exposedMaxFace P w ∧
      Δ = {u ∈ P | dotProduct w u = sSup ((dotProduct w) '' P)} := by
  obtain ⟨L, hL⟩ := hΔ.2 hΔ.1
  let w : Fin n → ℝ := fun j ↦ L (Pi.single j 1)
  have hLw : ∀ u : Fin n → ℝ, L u = dotProduct w u := by
    intro u
    have hu : u = ∑ j : Fin n, u j • Pi.single j 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    simp [dotProduct, w, mul_comm]
  have hΔ_eq : Δ = exposedMaxFace P w := by
    rw [hL]
    ext u
    simp [exposedMaxFace, hLw]
  obtain ⟨u₀, hu₀Δ⟩ := hΔ.1
  rw [hΔ_eq] at hu₀Δ
  have hsup_eq : sSup ((dotProduct w) '' P) = dotProduct w u₀ := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨dotProduct w u₀, ⟨u₀, hu₀Δ.1, rfl⟩⟩ ?_ ?_
    · rintro _ ⟨v, hvP, rfl⟩
      exact hu₀Δ.2 v hvP
    · intro r hr
      exact ⟨dotProduct w u₀, ⟨u₀, hu₀Δ.1, rfl⟩, hr⟩
  refine ⟨w, hΔ_eq, ?_⟩
  rw [hΔ_eq, hsup_eq]
  ext u
  simp only [mem_exposedMaxFace_iff, Set.mem_sep_iff, and_congr_right_iff]
  intro huP
  exact ⟨fun h ↦ le_antisymm (hu₀Δ.2 u huP) (h u₀ hu₀Δ.1),
    fun heq v hvP ↦ heq ▸ hu₀Δ.2 v hvP⟩

/-- Every polytope face `Δ` of `convexHull ℝ F` (with `F` finite) equals `convexHull ℝ (F ∩ Δ)`. -/
theorem IsPolytopeFace.eq_convexHull_inter {n : ℕ} {F Δ : Set (Fin n → ℝ)} (hF : F.Finite)
    (hΔ : IsPolytopeFace (convexHull ℝ F) Δ) :
    Δ = convexHull ℝ (F ∩ Δ) := by
  have hP_comp : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hP_conv : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hΔ_comp : IsCompact Δ := hΔ.isCompact hP_comp
  have hΔ_conv : Convex ℝ Δ := hΔ.convex hP_conv
  refine Subset.antisymm ?_ (convexHull_min inter_subset_right hΔ_conv)
  have hext : Δ.extremePoints ℝ ⊆ F ∩ Δ := fun z hz ↦
    ⟨extremePoints_convexHull_subset
      (hΔ.isExtreme.trans (isExtreme_singleton.mpr hz)).mem_extremePoints, hz.1⟩
  have hclos : closure (convexHull ℝ (Δ.extremePoints ℝ)) ⊆ convexHull ℝ (F ∩ Δ) :=
    closure_minimal (convexHull_mono hext) ((hF.inter_of_left Δ).isCompact_convexHull ℝ).isClosed
  rwa [closure_convexHull_extremePoints hΔ_comp hΔ_conv] at hclos

/-- The *Newton boundary at infinity* `\mathcal{N}_\infty(p)` of a single polynomial `p`, consisting
of all polytope faces of `newtonPolyhedronInf p` that do not contain `0`. -/
def newtonBoundaryInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Set (Fin n → ℝ)) :=
  {Δ | IsPolytopeFace (newtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ}

/-- Explicit defining formula for `newtonBoundaryInf`. -/
theorem newtonBoundaryInf_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    newtonBoundaryInf p =
      {Δ | IsPolytopeFace (newtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ} := rfl

/-- Membership characterization for `newtonBoundaryInf`. -/
@[simp, grind =] theorem mem_newtonBoundaryInf_iff {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {Δ : Set (Fin n → ℝ)} :
    Δ ∈ newtonBoundaryInf p ↔
      IsPolytopeFace (newtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ := Iff.rfl

/-- The *system Newton boundary at infinity* `\mathcal{N}_\infty(p)` of a polynomial map `p`,
consisting of all polytope faces of `systemNewtonPolyhedronInf p` that do not contain `0`. -/
def systemNewtonBoundaryInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Set (Fin n → ℝ)) :=
  {Δ | IsPolytopeFace (systemNewtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ}

/-- Explicit defining formula for `systemNewtonBoundaryInf`. -/
theorem systemNewtonBoundaryInf_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    systemNewtonBoundaryInf p =
      {Δ | IsPolytopeFace (systemNewtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ} := rfl

/-- Membership characterization for `systemNewtonBoundaryInf`. -/
@[simp, grind =] theorem mem_systemNewtonBoundaryInf_iff {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {Δ : Set (Fin n → ℝ)} :
    Δ ∈ systemNewtonBoundaryInf p ↔
      IsPolytopeFace (systemNewtonPolyhedronInf p) Δ ∧ (0 : Fin n → ℝ) ∉ Δ := Iff.rfl

private lemma dotProduct_finset_sum_right {n : ℕ} {ι : Type*} (w : Fin n → ℝ) (s : Finset ι)
    (f : ι → (Fin n → ℝ)) :
    dotProduct w (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct w (f i) := by
  simp only [← dotProductCLM_apply, map_sum]

private lemma mem_exposedMaxFace_of_sum_mem {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (w : Fin n → ℝ) {κ : Fin m → (Fin n → ℝ)}
    (hκ : ∀ i, κ i ∈ newtonPolyhedronInf (p i))
    (hsum : (∑ i, κ i) ∈ exposedMaxFace (systemNewtonPolyhedronInf p) w) :
    ∀ i, κ i ∈ exposedMaxFace (newtonPolyhedronInf (p i)) w := by
  have hne : ∀ i, (exposedMaxFace (newtonPolyhedronInf (p i)) w).Nonempty := fun i ↦
    (isPolytopeFace_exposedMaxFace (nonempty_newtonPolyhedronInf (p i))
      (isCompact_newtonPolyhedronInf (p i)) w).nonempty
  choose b hb using hne
  have hb_sum : (∑ i, b i) ∈ systemNewtonPolyhedronInf p := ⟨b, fun i ↦ (hb i).1, rfl⟩
  have hle_sum : ∑ i, dotProduct w (b i) ≤ ∑ i, dotProduct w (κ i) := by
    simpa [dotProduct_finset_sum_right] using hsum.2 (∑ i, b i) hb_sum
  have hterm_le : ∀ i, dotProduct w (κ i) ≤ dotProduct w (b i) :=
    fun i ↦ (hb i).2 (κ i) (hκ i)
  have hsum_eq : ∑ i, dotProduct w (κ i) = ∑ i, dotProduct w (b i) :=
    le_antisymm (Finset.sum_le_sum fun i _ ↦ hterm_le i) hle_sum
  have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin m)), dotProduct w (κ i) = dotProduct w (b i) :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp hsum_eq
  intro i
  refine ⟨hκ i, fun y hy ↦ ?_⟩
  rw [hterm_eq i (Finset.mem_univ i)]
  exact (hb i).2 y hy

private lemma exposedMaxFace_systemNewtonPolyhedronInf_eq_sum {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (w : Fin n → ℝ) :
    exposedMaxFace (systemNewtonPolyhedronInf p) w =
      {u | ∃ κ : Fin m → (Fin n → ℝ),
        (∀ i, κ i ∈ exposedMaxFace (newtonPolyhedronInf (p i)) w) ∧ u = ∑ i, κ i} := by
  ext u
  constructor
  · intro hu
    rcases hu.1 with ⟨κ, hκ, rfl⟩
    exact ⟨κ, mem_exposedMaxFace_of_sum_mem p w hκ hu, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩
    refine ⟨⟨κ, fun i ↦ (hκ i).1, rfl⟩, ?_⟩
    rintro v ⟨η, hη, rfl⟩
    simp only [dotProduct_finset_sum_right]
    exact Finset.sum_le_sum fun i _ ↦ (hκ i).2 (η i) (hη i)

/-- **Unique Minkowski-sum face decomposition** for `systemNewtonPolyhedronInf`: every polytope
face `Δ` of `\mathcal{N}(p_1) + \cdots + \mathcal{N}(p_m)` decomposes uniquely as a Minkowski sum
`Δ = Δ_1 + \cdots + Δ_m` of polytope faces `Δ_i` of `\mathcal{N}(p_i)`. -/
theorem existsUnique_face_decomposition_systemNewtonPolyhedronInf {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) {Δ : Set (Fin n → ℝ)}
    (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) :
    ∃! Δi : Fin m → Set (Fin n → ℝ),
      (∀ i : Fin m, IsPolytopeFace (newtonPolyhedronInf (p i)) (Δi i)) ∧
      Δ = {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ Δi i) ∧ u = ∑ i, κ i} := by
  classical
  obtain ⟨w, hΔw, -⟩ := hΔ.exists_weight_eq_sSup
  let Δi : Fin m → Set (Fin n → ℝ) := fun i ↦ exposedMaxFace (newtonPolyhedronInf (p i)) w
  have hΔi_face : ∀ i, IsPolytopeFace (newtonPolyhedronInf (p i)) (Δi i) := fun i ↦
    isPolytopeFace_exposedMaxFace (nonempty_newtonPolyhedronInf (p i))
      (isCompact_newtonPolyhedronInf (p i)) w
  have hΔ_sum : Δ = {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ Δi i) ∧ u = ∑ i, κ i} :=
    hΔw.trans (exposedMaxFace_systemNewtonPolyhedronInf_eq_sum p w)
  refine ⟨Δi, ⟨hΔi_face, hΔ_sum⟩, ?_⟩
  rintro Δ' ⟨hΔ'_face, hΔ'_sum⟩
  have hsub_left : ∀ j : Fin m, Δ' j ⊆ Δi j := by
    choose c hc using fun k ↦ (hΔ'_face k).nonempty
    intro j y hy
    let κ : Fin m → (Fin n → ℝ) := Function.update c j y
    have hκ_mem' : ∀ k, κ k ∈ Δ' k := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [κ] using hy
      · simpa [κ, hk] using hc k
    have hsum_Δ : (∑ k, κ k) ∈ exposedMaxFace (systemNewtonPolyhedronInf p) w := by
      rw [← hΔw, hΔ'_sum]
      exact ⟨κ, hκ_mem', rfl⟩
    have hκ_P : ∀ k, κ k ∈ newtonPolyhedronInf (p k) :=
      fun k ↦ (hΔ'_face k).subset (hκ_mem' k)
    simpa [κ, Δi] using mem_exposedMaxFace_of_sum_mem p w hκ_P hsum_Δ j
  ext i₀ u
  refine ⟨fun hu ↦ hsub_left i₀ hu, fun hu ↦ ?_⟩
  obtain ⟨w₀, hw₀_eq, -⟩ := (hΔ'_face i₀).exists_weight_eq_sSup
  have hd_ex : ∀ j : Fin m, ∃ d ∈ Δ' j, ∀ z ∈ Δ' j, dotProduct w₀ d ≤ dotProduct w₀ z := by
    intro j
    have hcomp_j : IsCompact (Δ' j) := (hΔ'_face j).isCompact (isCompact_newtonPolyhedronInf (p j))
    have hcont_j : ContinuousOn (dotProduct w₀) (Δ' j) :=
      (dotProductCLM w₀).continuous.continuousOn.congr fun x _ ↦ (dotProductCLM_apply w₀ x).symm
    obtain ⟨d, hd_mem, hd_min⟩ := hcomp_j.exists_isMinOn (hΔ'_face j).nonempty hcont_j
    exact ⟨d, hd_mem, fun z hz ↦ hd_min hz⟩
  choose d hd_mem hd_min using hd_ex
  let κ : Fin m → (Fin n → ℝ) := Function.update d i₀ u
  have hκ_Δi : ∀ j, κ j ∈ Δi j := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simpa [κ] using hu
    · simpa [κ, hj] using hsub_left j (hd_mem j)
  have hsum_in_Δ' : (∑ j, κ j) ∈ {v | ∃ η : Fin m → (Fin n → ℝ),
      (∀ j, η j ∈ Δ' j) ∧ v = ∑ j, η j} := by
    rw [← hΔ'_sum, hΔ_sum]
    exact ⟨κ, hκ_Δi, rfl⟩
  rcases hsum_in_Δ' with ⟨η, hη, hsum_eq⟩
  have hdot_eq : ∑ j, dotProduct w₀ (κ j) = ∑ j, dotProduct w₀ (η j) := by
    rw [← dotProduct_finset_sum_right, ← dotProduct_finset_sum_right, hsum_eq]
  have hsplit_κ := Finset.add_sum_erase Finset.univ (fun j ↦ dotProduct w₀ (κ j))
    (Finset.mem_univ i₀)
  have hsplit_η := Finset.add_sum_erase Finset.univ (fun j ↦ dotProduct w₀ (η j))
    (Finset.mem_univ i₀)
  have herase_le : ∑ j ∈ Finset.univ.erase i₀, dotProduct w₀ (κ j) ≤
      ∑ j ∈ Finset.univ.erase i₀, dotProduct w₀ (η j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [show κ j = d j from Function.update_of_ne (Finset.ne_of_mem_erase hj) u d]
    exact hd_min j (η j) (hη j)
  have hκ_i₀ : κ i₀ = u := Function.update_self i₀ u d
  have hle_u : dotProduct w₀ (η i₀) ≤ dotProduct w₀ u := by
    rw [hκ_i₀] at hsplit_κ
    linarith
  have hη_exp : η i₀ ∈ exposedMaxFace (newtonPolyhedronInf (p i₀)) w₀ := hw₀_eq ▸ hη i₀
  rw [hw₀_eq]
  exact ⟨(hΔi_face i₀).subset hu, fun z hz ↦ (hη_exp.2 z hz).trans hle_u⟩

/-- The `i`-th face component `Δ_i` in the unique Minkowski-sum decomposition
`Δ = Δ_1 + \cdots + Δ_m` of a polytope face `Δ` of `systemNewtonPolyhedronInf p`. -/
noncomputable def systemFaceComponent {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) :
    Fin m → Set (Fin n → ℝ) :=
  (existsUnique_face_decomposition_systemNewtonPolyhedronInf p hΔ).choose

/-- Each `systemFaceComponent p Δ hΔ i` is a polytope face of `newtonPolyhedronInf (p i)`. -/
theorem systemFaceComponent_isPolytopeFace {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) (i : Fin m) :
    IsPolytopeFace (newtonPolyhedronInf (p i)) (systemFaceComponent p Δ hΔ i) :=
  (existsUnique_face_decomposition_systemNewtonPolyhedronInf p hΔ).choose_spec.1.1 i

/-- The Minkowski sum of `systemFaceComponent p Δ hΔ` equals `Δ`. -/
theorem systemFaceComponent_sum_eq {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) :
    Δ = {u | ∃ κ : Fin m → (Fin n → ℝ),
      (∀ i, κ i ∈ systemFaceComponent p Δ hΔ i) ∧ u = ∑ i, κ i} :=
  (existsUnique_face_decomposition_systemNewtonPolyhedronInf p hΔ).choose_spec.1.2

/-- Uniqueness of `systemFaceComponent`: any tuple of component faces summing to `Δ` equals
`systemFaceComponent p Δ hΔ`. -/
theorem systemFaceComponent_unique {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ)
    {Δ' : Fin m → Set (Fin n → ℝ)}
    (hface : ∀ i, IsPolytopeFace (newtonPolyhedronInf (p i)) (Δ' i))
    (hsum : Δ = {u | ∃ κ : Fin m → (Fin n → ℝ), (∀ i, κ i ∈ Δ' i) ∧ u = ∑ i, κ i}) :
    Δ' = systemFaceComponent p Δ hΔ :=
  (existsUnique_face_decomposition_systemNewtonPolyhedronInf p hΔ).choose_spec.2 Δ' ⟨hface, hsum⟩

/-- Explicit evaluation of `systemFaceComponent` on an `exposedMaxFace` cut out by `w`. -/
theorem systemFaceComponent_exposedMaxFace {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (w : Fin n → ℝ) :
    systemFaceComponent p (exposedMaxFace (systemNewtonPolyhedronInf p) w)
      (isPolytopeFace_exposedMaxFace (nonempty_systemNewtonPolyhedronInf p)
        (isCompact_systemNewtonPolyhedronInf p) w) =
      fun i ↦ exposedMaxFace (newtonPolyhedronInf (p i)) w :=
  (systemFaceComponent_unique p _ _
    (fun i ↦ isPolytopeFace_exposedMaxFace (nonempty_newtonPolyhedronInf (p i))
      (isCompact_newtonPolyhedronInf (p i)) w)
    (exposedMaxFace_systemNewtonPolyhedronInf_eq_sum p w)).symm

/-! ### 3. Principal Parts at Infinity and Khovanskii Non-Degeneracy -/

/-- The *principal part at infinity* `p_S` of a polynomial `p : MvPolynomial (Fin n) ℝ` with
respect to a subset `S ⊆ ℝ^n`, defined as the sum of monomial terms `a_κ X^κ` of `p` with
`exponentCast κ ∈ S`. -/
noncomputable def principalPartInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (S : Set (Fin n → ℝ)) : MvPolynomial (Fin n) ℝ := by
  classical
  exact ∑ u ∈ p.support,
    if MvPolynomial.exponentCast u ∈ S then MvPolynomial.monomial u (p.coeff u) else 0

/-- Explicit sum formula for `principalPartInf` under a decidability instance on `S`. -/
theorem principalPartInf_eq_sum {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℝ))
    [DecidablePred (· ∈ S)] :
    principalPartInf p S = ∑ u ∈ p.support,
      if MvPolynomial.exponentCast u ∈ S then MvPolynomial.monomial u (p.coeff u) else 0 := by
  unfold principalPartInf
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs <;> rfl

/-- Coefficient formula for `principalPartInf`. -/
theorem coeff_principalPartInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℝ))
    [DecidablePred (· ∈ S)] (u : Fin n →₀ ℕ) :
    (principalPartInf p S).coeff u =
      if MvPolynomial.exponentCast u ∈ S then p.coeff u else 0 := by
  rw [principalPartInf_eq_sum, MvPolynomial.coeff_sum]
  by_cases hu : u ∈ p.support
  · rw [Finset.sum_eq_single u]
    · split_ifs <;> simp
    · intro v _ hvu
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hvu]
      · simp
    · intro hnot; exact absurd hu hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hu, ite_self]
    · intro v hv
      have hvu : v ≠ u := fun h ↦ hu (h ▸ hv)
      split_ifs
      · simp [MvPolynomial.coeff_monomial, hvu]
      · simp

/-- Coefficient of `principalPartInf p S` at `u` when `exponentCast u ∈ S`. -/
theorem coeff_principalPartInf_of_mem {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {S : Set (Fin n → ℝ)} {u : Fin n →₀ ℕ} (hu : MvPolynomial.exponentCast u ∈ S) :
    (principalPartInf p S).coeff u = p.coeff u := by
  classical
  rw [coeff_principalPartInf, ite_eq_left hu]

/-- Coefficient of `principalPartInf p S` at `u` when `exponentCast u ∉ S`. -/
theorem coeff_principalPartInf_of_notMem {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {S : Set (Fin n → ℝ)} {u : Fin n →₀ ℕ} (hu : MvPolynomial.exponentCast u ∉ S) :
    (principalPartInf p S).coeff u = 0 := by
  classical
  rw [coeff_principalPartInf, ite_eq_right hu]

/-- Support characterization for `principalPartInf`. -/
@[grind =] theorem mem_support_principalPartInf_iff {n : ℕ}
    {p : MvPolynomial (Fin n) ℝ} {S : Set (Fin n → ℝ)} {u : Fin n →₀ ℕ} :
    u ∈ (principalPartInf p S).support ↔ u ∈ p.support ∧ MvPolynomial.exponentCast u ∈ S := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_principalPartInf]
  split_ifs with h <;> simp [h]

/-- Pointwise evaluation formula for `principalPartInf`. -/
theorem eval_principalPartInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (S : Set (Fin n → ℝ))
    [DecidablePred (· ∈ S)] (x : Fin n → ℝ) :
    MvPolynomial.eval x (principalPartInf p S) =
      ∑ u ∈ p.support,
        if MvPolynomial.exponentCast u ∈ S then p.coeff u * ∏ j : Fin n, x j ^ u j else 0 := by
  rw [principalPartInf_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · simp [MvPolynomial.eval_monomial]
  · simp

private lemma coeff_X_mul_pderiv {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (j : Fin n)
    (u : Fin n →₀ ℕ) :
    (MvPolynomial.X j * MvPolynomial.pderiv j q).coeff u = (u j : ℝ) * q.coeff u := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, mul_add, ← MvPolynomial.coeffAddMonoidHom_apply, map_add,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      ih₁, ih₂, ← mul_add, ← MvPolynomial.coeffAddMonoidHom_apply u (q₁ + q₂), map_add,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply]
  | monomial v r =>
    rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial, nsmul_eq_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hvu
    · subst hvu; ring
    · ring

/-- Toric partial derivations `X_j * \partial_{X_j}` commute with `principalPartInf`. -/
theorem X_mul_pderiv_principalPartInf {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (S : Set (Fin n → ℝ)) (j : Fin n) :
    MvPolynomial.X j * MvPolynomial.pderiv j (principalPartInf p S) =
      principalPartInf (MvPolynomial.X j * MvPolynomial.pderiv j p) S := by
  classical
  ext u
  rw [coeff_X_mul_pderiv, coeff_principalPartInf, coeff_principalPartInf, coeff_X_mul_pderiv]
  split_ifs <;> ring

/-- The system principal part `p_Δ = (p_{1, Δ_1}, ..., p_{m, Δ_m})` of `p` with respect to a
polytope face `Δ` of `systemNewtonPolyhedronInf p`. -/
noncomputable def systemPrincipalPartInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) :
    Fin m → MvPolynomial (Fin n) ℝ :=
  fun i ↦ principalPartInf (p i) (systemFaceComponent p Δ hΔ i)

/-- Explicit defining formula for `systemPrincipalPartInf`. -/
theorem systemPrincipalPartInf_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ)
    (Δ : Set (Fin n → ℝ)) (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) :
    systemPrincipalPartInf p Δ hΔ =
      fun i ↦ principalPartInf (p i) (systemFaceComponent p Δ hΔ i) := rfl

/-- Component evaluation formula for `systemPrincipalPartInf`. -/
@[simp, grind =] theorem systemPrincipalPartInf_apply {n m : ℕ}
    (p : Fin m → MvPolynomial (Fin n) ℝ) (Δ : Set (Fin n → ℝ))
    (hΔ : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ) (i : Fin m) :
    systemPrincipalPartInf p Δ hΔ i =
      principalPartInf (p i) (systemFaceComponent p Δ hΔ i) := rfl

/-- The `m × n` toric Jacobian matrix `(x_j * (\partial q_i / \partial x_j)(x))_{i, j}` of a
polynomial system `q : Fin m → MvPolynomial (Fin n) ℝ` at `x : Fin n → ℝ`. -/
noncomputable def toricJacobianMatrix {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q i))

/-- Explicit defining formula for `toricJacobianMatrix`. -/
theorem toricJacobianMatrix_def {n m : ℕ} (q : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    toricJacobianMatrix q x =
      Matrix.of fun i j ↦ x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q i)) := rfl

/-- Entry evaluation formula for `toricJacobianMatrix`. -/
@[simp, grind =] theorem toricJacobianMatrix_apply {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    toricJacobianMatrix q x i j = x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q i)) := rfl

/-- Full row rank `rank = m` of `toricJacobianMatrix q x` is equivalent to `ℝ`-linear
independence of its `m` rows. -/
theorem toricJacobianMatrix_rank_eq_iff_linearIndependent {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (toricJacobianMatrix q x).rank = m ↔
      LinearIndependent ℝ (toricJacobianMatrix q x).row := by
  rw [(toricJacobianMatrix q x).rank_eq_finrank_span_row,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, eq_comm]

/-- Full row rank `rank = m` of `toricJacobianMatrix q x` is equivalent to triviality of its left
kernel `c ↦ ∑ i, c_i * (x_j * \partial_j q_i(x))`. -/
theorem toricJacobianMatrix_rank_eq_iff_forall_comb_eq_zero {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (toricJacobianMatrix q x).rank = m ↔
      ∀ c : Fin m → ℝ,
        (∀ j : Fin n,
          ∑ i : Fin m, c i * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q i))) = 0) →
        c = 0 := by
  rw [toricJacobianMatrix_rank_eq_iff_linearIndependent, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    ext i
    exact h c (funext fun j ↦ by simpa [Finset.sum_apply] using hc j) i
  · intro h c hc i
    have hcj : ∀ j : Fin n,
        ∑ l : Fin m, c l * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q l))) = 0 :=
      fun j ↦ by simpa [Finset.sum_apply] using congrFun hc j
    exact congrFun (h c hcj) i

/-- On the algebraic torus `(ℝ \ {0})^n`, full row rank of `toricJacobianMatrix q x` is equivalent
to `ℝ`-linear independence of the Euclidean gradient vectors `i ↦ (\partial_j q_i(x))_j`. -/
theorem toricJacobianMatrix_rank_eq_iff_linearIndependent_pderiv {n m : ℕ}
    (q : Fin m → MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ} (hx : ∀ j : Fin n, x j ≠ 0) :
    (toricJacobianMatrix q x).rank = m ↔
      LinearIndependent ℝ (fun (i : Fin m) (j : Fin n) ↦
        MvPolynomial.eval x (MvPolynomial.pderiv j (q i))) := by
  rw [toricJacobianMatrix_rank_eq_iff_forall_comb_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i
    have htoric : ∀ j : Fin n,
        ∑ l : Fin m, c l * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q l))) = 0 := by
      intro j
      have hj : ∑ l : Fin m, c l * MvPolynomial.eval x (MvPolynomial.pderiv j (q l)) = 0 := by
        simpa [Finset.sum_apply] using congrFun hc j
      calc
        ∑ l : Fin m, c l * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q l)))
            = x j * ∑ l : Fin m, c l * MvPolynomial.eval x (MvPolynomial.pderiv j (q l)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 0 := by rw [hj, mul_zero]
    exact congrFun (h c htoric) i
  · intro h c hc
    ext i
    refine h c (funext fun j ↦ ?_) i
    have hmul : x j * ∑ l : Fin m, c l * MvPolynomial.eval x (MvPolynomial.pderiv j (q l)) = 0 := by
      calc
        x j * ∑ l : Fin m, c l * MvPolynomial.eval x (MvPolynomial.pderiv j (q l))
            = ∑ l : Fin m, c l * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j (q l))) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 0 := hc j
    have hj := (mul_eq_zero.mp hmul).resolve_left (hx j)
    simpa [Finset.sum_apply] using hj

/-- A polynomial map `p : Fin m → MvPolynomial (Fin n) ℝ` is *Khovanskii non-degenerate at
infinity* if for every face `Δ ∈ systemNewtonBoundaryInf p` and every torus point
`x ∈ (ℝ \ {0})^n` with `p_Δ(x) = 0`, the `m × n` toric Jacobian matrix of `p_Δ` at `x` has
rank `m`. -/
def IsKhovanskiiNondegenerateInf {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ (Δ : Set (Fin n → ℝ)) (hΔ : Δ ∈ systemNewtonBoundaryInf p) (x : Fin n → ℝ),
    (∀ j : Fin n, x j ≠ 0) →
    (∀ i : Fin m, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i) = 0) →
    (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ.1) x).rank = m

/-- Explicit defining formula for `IsKhovanskiiNondegenerateInf`. -/
theorem isKhovanskiiNondegenerateInf_def {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    IsKhovanskiiNondegenerateInf p =
      ∀ (Δ : Set (Fin n → ℝ)) (hΔ : Δ ∈ systemNewtonBoundaryInf p) (x : Fin n → ℝ),
        (∀ j : Fin n, x j ≠ 0) →
        (∀ i : Fin m, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i) = 0) →
        (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ.1) x).rank = m :=
  rfl

/-- Unfolding characterization of `IsKhovanskiiNondegenerateInf`. -/
@[simp, grind =] theorem isKhovanskiiNondegenerateInf_iff {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} :
    IsKhovanskiiNondegenerateInf p ↔
      ∀ (Δ : Set (Fin n → ℝ)) (hΔ : Δ ∈ systemNewtonBoundaryInf p) (x : Fin n → ℝ),
        (∀ j : Fin n, x j ≠ 0) →
        (∀ i : Fin m, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i) = 0) →
        (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ.1) x).rank = m :=
  Iff.rfl

/-- Equivalent characterization of `IsKhovanskiiNondegenerateInf` via linear independence of the
principal-part gradient vectors on `(ℝ \ {0})^n`. -/
theorem isKhovanskiiNondegenerateInf_iff_linearIndependent_pderiv {n m : ℕ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} :
    IsKhovanskiiNondegenerateInf p ↔
      ∀ (Δ : Set (Fin n → ℝ)) (hΔ : Δ ∈ systemNewtonBoundaryInf p) (x : Fin n → ℝ),
        (∀ j : Fin n, x j ≠ 0) →
        (∀ i : Fin m, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i) = 0) →
        LinearIndependent ℝ (fun (i : Fin m) (j : Fin n) ↦
          MvPolynomial.eval x (MvPolynomial.pderiv j (systemPrincipalPartInf p Δ hΔ.1 i))) := by
  refine forall_congr' fun Δ ↦ forall_congr' fun hΔ ↦ forall_congr' fun x ↦
    imp_congr_right fun hx ↦ imp_congr_right fun _ ↦ ?_
  exact toricJacobianMatrix_rank_eq_iff_linearIndependent_pderiv _ hx

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

private lemma convex_dotProduct_le {n : ℕ} (q : Fin n → ℝ) (B : ℝ) :
    Convex ℝ {v : Fin n → ℝ | dotProduct q v ≤ B} := by
  intro a ha b hb s r hs hr hsr
  simp only [Set.mem_ofPred_eq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
  calc
    ∑ i : Fin n, q i * (s * a i + r * b i)
        = s * ∑ i : Fin n, q i * a i + r * ∑ i : Fin n, q i * b i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ s * B + r * B := add_le_add (mul_le_mul_of_nonneg_left ha hs)
        (mul_le_mul_of_nonneg_left hb hr)
    _ = B := by rw [← add_mul, hsr, one_mul]

private lemma dotProduct_single_two (q : Fin 2 → ℝ) (j : Fin 2) :
    dotProduct q (MvPolynomial.exponentCast (Finsupp.single j 2)) = 2 * q j := by
  fin_cases j <;> simp [dotProduct, Fin.sum_univ_two] <;> ring

private lemma notMem_boundary_all_nonpos {m : ℕ} (p : Fin m → MvPolynomial (Fin 2) ℝ)
    {Δ : Set (Fin 2 → ℝ)} (hΔ : Δ ∈ systemNewtonBoundaryInf p) (q : Fin 2 → ℝ)
    (hΔq : Δ = exposedMaxFace (systemNewtonPolyhedronInf p) q) :
    0 < q 0 ∨ 0 < q 1 := by
  by_contra! hle
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Δ := by
    rw [hΔq]
    refine ⟨zero_mem_systemNewtonPolyhedronInf p, ?_⟩
    rintro v ⟨κ, hκ, rfl⟩
    rw [dotProduct_finset_sum_right, dotProduct_zero]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [nonneg_of_mem_newtonPolyhedronInf (hκ i) 0,
      nonneg_of_mem_newtonPolyhedronInf (hκ i) 1, hle.1, hle.2]
  exact hΔ.2 h0_mem

/-- Non-vacuous boundary-zero witness in dimension `(n, m) = (2, 1)`:
`F(x_0, x_1) = (x_0^2 - x_1^2)` is convenient and Khovanskii non-degenerate at infinity, and
admits a boundary face `Δ ∈ systemNewtonBoundaryInf p` together with a torus solution
`x ∈ (ℝ \ {0})^2` of `p_Δ(x) = 0` where the toric Jacobian has full rank `1`. -/
theorem exists_convenient_khovanskiiNondegenerateInf_nonempty_torus_zero :
    ∃ (p : Fin 1 → MvPolynomial (Fin 2) ℝ) (Δ : Set (Fin 2 → ℝ))
      (hΔ : Δ ∈ systemNewtonBoundaryInf p) (x : Fin 2 → ℝ),
      IsConvenientSystem p ∧ IsKhovanskiiNondegenerateInf p ∧
      (∀ j : Fin 2, x j ≠ 0) ∧
      (∀ i : Fin 1, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 i) = 0) ∧
      (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ.1) x).rank = 1 := by
  classical
  let p0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ p0
  let u0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let u1 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have h01 : u0 ≠ u1 := fun h ↦ by simpa [u0, u1] using DFunLike.congr_fun h 0
  have h10 : u1 ≠ u0 := h01.symm
  have hp0_coeff0 : p0.coeff u0 = 1 := by
    simp only [p0, u0, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      MvPolynomial.coeff_X_pow, ite_true]
    rw [ite_eq_right h01.symm, sub_zero]
  have hp0_coeff1 : p0.coeff u1 = -1 := by
    simp only [p0, u1, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      MvPolynomial.coeff_X_pow, ite_true]
    rw [ite_eq_right h01, zero_sub]
  have h0_supp : u0 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff0])
  have h1_supp : u1 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff1])
  have hsupp_sub : p0.support ⊆ {u0, u1} := fun u hu ↦ by
    by_cases hu0 : u = u0
    · simp [hu0]
    · by_cases hu1 : u = u1
      · simp [hu1]
      · exfalso
        apply MvPolynomial.mem_support_iff.mp hu
        simp [p0, u0, u1, MvPolynomial.coeff_X_pow, Ne.symm hu0, Ne.symm hu1]
  have hsupp_eq : p0.support = {u0, u1} := Finset.Subset.antisymm hsupp_sub fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact h0_supp
    · rw [Finset.mem_singleton.mp hu']; exact h1_supp
  have hconv : IsConvenientSystem p := by
    rw [isConvenientSystem_iff_exists_axis_monomial]
    intro _ j
    fin_cases j
    · exact ⟨2, by decide, h0_supp⟩
    · exact ⟨2, by decide, h1_supp⟩
  have hface_eval : ∀ (q : Fin 2 → ℝ) (B : ℝ),
      dotProduct q (MvPolynomial.exponentCast u0) ≤ B →
      dotProduct q (MvPolynomial.exponentCast u1) ≤ B →
      0 ≤ B →
      ∀ v ∈ newtonPolyhedronInf p0, dotProduct q v ≤ B := fun q B hB0 hB1 hBnn v hv ↦ by
    refine convexHull_min ?_ (convex_dotProduct_le q B) hv
    rintro w (⟨u, hu, rfl⟩ | rfl)
    · rcases Finset.mem_insert.mp (hsupp_sub hu) with rfl | hu'
      · exact hB0
      · rw [Finset.mem_singleton.mp hu']; exact hB1
    · simp [hBnn]
  have hkhov : IsKhovanskiiNondegenerateInf p := by
    intro Δ hΔ x hx hzero
    obtain ⟨q, hΔq, -⟩ := hΔ.1.exists_weight_eq_sSup
    have hcomp_eq : systemFaceComponent p Δ hΔ.1 0 = exposedMaxFace (newtonPolyhedronInf p0) q := by
      have hsub := systemFaceComponent_exposedMaxFace p q
      convert congrFun hsub 0 using 2
    have hpos_q : 0 < q 0 ∨ 0 < q 1 := notMem_boundary_all_nonpos p hΔ q hΔq
    have hdot0 : dotProduct q (MvPolynomial.exponentCast u0) = 2 * q 0 := dotProduct_single_two q 0
    have hdot1 : dotProduct q (MvPolynomial.exponentCast u1) = 2 * q 1 := dotProduct_single_two q 1
    by_cases hlt01 : q 0 < q 1
    · have hq1_pos : 0 < q 1 := hpos_q.elim (fun h0 ↦ by linarith) id
      have h0_not : MvPolynomial.exponentCast u0 ∉ systemFaceComponent p Δ hΔ.1 0 := by
        rw [hcomp_eq]
        intro hmem
        have := hmem.2 _ (exponentCast_mem_newtonPolyhedronInf h1_supp)
        linarith [hdot0, hdot1]
      have h1_in : MvPolynomial.exponentCast u1 ∈ systemFaceComponent p Δ hΔ.1 0 := by
        rw [hcomp_eq]
        refine ⟨exponentCast_mem_newtonPolyhedronInf h1_supp, fun v hv ↦ ?_⟩
        rw [hdot1]
        exact hface_eval q (2 * q 1) (by linarith) hdot1.le (by linarith) v hv
      have heval : MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 0) = - x 1 ^ 2 := by
        rw [systemPrincipalPartInf_apply, eval_principalPartInf]
        change ∑ u ∈ p0.support, _ = _
        rw [hsupp_eq, Finset.sum_pair h01, ite_eq_right h0_not, ite_eq_left h1_in, hp0_coeff1,
          zero_add, Fin.prod_univ_two]
        simp [u1]
      have hx1 : x 1 = 0 := by have := hzero 0; rw [heval] at this; nlinarith
      exact absurd hx1 (hx 1)
    · by_cases hlt10 : q 1 < q 0
      · have hq0_pos : 0 < q 0 := hpos_q.elim id (fun h1 ↦ by linarith)
        have h1_not : MvPolynomial.exponentCast u1 ∉ systemFaceComponent p Δ hΔ.1 0 := by
          rw [hcomp_eq]
          intro hmem
          have := hmem.2 _ (exponentCast_mem_newtonPolyhedronInf h0_supp)
          linarith [hdot0, hdot1]
        have h0_in : MvPolynomial.exponentCast u0 ∈ systemFaceComponent p Δ hΔ.1 0 := by
          rw [hcomp_eq]
          refine ⟨exponentCast_mem_newtonPolyhedronInf h0_supp, fun v hv ↦ ?_⟩
          rw [hdot0]
          exact hface_eval q (2 * q 0) hdot0.le (by linarith) (by linarith) v hv
        have heval : MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 0) = x 0 ^ 2 := by
          rw [systemPrincipalPartInf_apply, eval_principalPartInf]
          change ∑ u ∈ p0.support, _ = _
          rw [hsupp_eq, Finset.sum_pair h01, ite_eq_left h0_in, ite_eq_right h1_not, hp0_coeff0,
            add_zero, Fin.prod_univ_two]
          simp [u0]
        have hx0 : x 0 = 0 := by have := hzero 0; rw [heval] at this; nlinarith
        exact absurd hx0 (hx 0)
      · have hqeq : q 0 = q 1 := le_antisymm (not_lt.mp hlt10) (not_lt.mp hlt01)
        have hq0_pos : 0 < q 0 := hpos_q.elim id (fun h1 ↦ by linarith)
        have h0_in : MvPolynomial.exponentCast u0 ∈ systemFaceComponent p Δ hΔ.1 0 := by
          rw [hcomp_eq]
          refine ⟨exponentCast_mem_newtonPolyhedronInf h0_supp, fun v hv ↦ ?_⟩
          rw [hdot0]
          exact hface_eval q (2 * q 0) hdot0.le (by rw [hdot1, hqeq]) (by linarith) v hv
        have h1_in : MvPolynomial.exponentCast u1 ∈ systemFaceComponent p Δ hΔ.1 0 := by
          rw [hcomp_eq]
          refine ⟨exponentCast_mem_newtonPolyhedronInf h1_supp, fun v hv ↦ ?_⟩
          rw [hdot1, ← hqeq]
          exact hface_eval q (2 * q 0) hdot0.le (by rw [hdot1, hqeq]) (by linarith) v hv
        have hpΔ_eq : systemPrincipalPartInf p Δ hΔ.1 0 = p0 := by
          ext u
          rw [systemPrincipalPartInf_apply]
          by_cases hu : u ∈ p0.support
          · rw [coeff_principalPartInf_of_mem p0]
            rcases Finset.mem_insert.mp (hsupp_sub hu) with rfl | hu'
            · exact h0_in
            · rw [Finset.mem_singleton.mp hu']; exact h1_in
          · by_cases hmem : MvPolynomial.exponentCast u ∈ systemFaceComponent p Δ hΔ.1 0
            · rw [coeff_principalPartInf_of_mem p0 hmem]
            · rw [coeff_principalPartInf_of_notMem p0 hmem, MvPolynomial.notMem_support_iff.mp hu]
        rw [toricJacobianMatrix_rank_eq_iff_forall_comb_eq_zero]
        intro c hc
        have h0 := hc 0
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hpΔ_eq, p0] at h0
        have hpderiv0 : MvPolynomial.pderiv (0 : Fin 2)
            (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
            2 * MvPolynomial.X 0 := by
          rw [sub_eq_add_neg, map_add, map_neg, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
            MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide)]
          simp
        rw [hpderiv0] at h0
        simp only [map_mul, map_ofNat, MvPolynomial.eval_X] at h0
        have hc0 : c 0 = 0 := by
          rcases mul_eq_zero.mp h0 with hc0 | hxsq
          · exact hc0
          · exfalso
            have hx0' : x 0 = 0 := by nlinarith
            exact hx 0 hx0'
        ext i; fin_cases i; exact hc0
  let q1 : Fin 2 → ℝ := fun _ ↦ 1
  let Δ : Set (Fin 2 → ℝ) := exposedMaxFace (systemNewtonPolyhedronInf p) q1
  have hΔ_face : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ :=
    isPolytopeFace_exposedMaxFace (nonempty_systemNewtonPolyhedronInf p)
      (isCompact_systemNewtonPolyhedronInf p) q1
  have h0_not_Δ : (0 : Fin 2 → ℝ) ∉ Δ := by
    intro h0
    have hmem : MvPolynomial.exponentCast u0 ∈ systemNewtonPolyhedronInf p := by
      rw [systemNewtonPolyhedronInf_fin_one]
      exact exponentCast_mem_newtonPolyhedronInf h0_supp
    have hle := h0.2 _ hmem
    have hdot_u0 : dotProduct q1 (MvPolynomial.exponentCast u0) = 2 := by
      rw [dotProduct_single_two]; norm_num [q1]
    rw [dotProduct_zero, hdot_u0] at hle
    linarith
  have hΔ_bdry : Δ ∈ systemNewtonBoundaryInf p := ⟨hΔ_face, h0_not_Δ⟩
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hcomp_eq : systemFaceComponent p Δ hΔ_face 0 = exposedMaxFace (newtonPolyhedronInf p0) q1 :=
    congrFun (systemFaceComponent_exposedMaxFace p q1) 0
  have hpΔ_eq : systemPrincipalPartInf p Δ hΔ_face 0 = p0 := by
    ext u
    rw [systemPrincipalPartInf_apply]
    by_cases hu : u ∈ p0.support
    · rw [coeff_principalPartInf_of_mem p0]
      rw [hcomp_eq]
      have hdot_u : dotProduct q1 (MvPolynomial.exponentCast u) = 2 := by
        rcases Finset.mem_insert.mp (hsupp_sub hu) with rfl | hu'
        · rw [dotProduct_single_two]; norm_num [q1]
        · rw [Finset.mem_singleton.mp hu', dotProduct_single_two]; norm_num [q1]
      refine ⟨exponentCast_mem_newtonPolyhedronInf hu, fun v hv ↦ ?_⟩
      rw [hdot_u]
      exact hface_eval q1 2 (by rw [dotProduct_single_two]; norm_num [q1])
        (by rw [dotProduct_single_two]; norm_num [q1]) zero_le_two v hv
    · by_cases hmem : MvPolynomial.exponentCast u ∈ systemFaceComponent p Δ hΔ_face 0
      · rw [coeff_principalPartInf_of_mem p0 hmem]
      · rw [coeff_principalPartInf_of_notMem p0 hmem, MvPolynomial.notMem_support_iff.mp hu]
  have hx_ne : ∀ j : Fin 2, x j ≠ 0 := fun _ ↦ one_ne_zero
  have hx_zero : ∀ i : Fin 1, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ_face i) = 0 := by
    intro i; fin_cases i
    change MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ_face 0) = 0
    rw [hpΔ_eq]
    simp [p0, x]
  have hrank : (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ_face) x).rank = 1 :=
    hkhov Δ hΔ_bdry x hx_ne hx_zero
  exact ⟨p, Δ, hΔ_bdry, x, hconv, hkhov, hx_ne, hx_zero, hrank⟩

/-- Sharpness witness showing that convenience alone does not imply Khovanskii non-degeneracy
at infinity: `p(x_0, x_1) = (x_0 - x_1)^2` is convenient, yet its top face principal part
vanishes on `(1, 1) ∈ (ℝ \ {0})^2` where the toric Jacobian is identically zero. -/
theorem exists_not_isKhovanskiiNondegenerateInf_convenient :
    ∃ p : Fin 1 → MvPolynomial (Fin 2) ℝ,
      IsConvenientSystem p ∧ ¬ IsKhovanskiiNondegenerateInf p := by
  classical
  let p0 : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ p0
  let u0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let u1 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  let u01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have h0_ne_1 : u0 ≠ u1 := fun h ↦ by simpa [u0, u1] using DFunLike.congr_fun h 0
  have h0_ne_01 : u0 ≠ u01 := fun h ↦ by simpa [u0, u01] using DFunLike.congr_fun h 0
  have h1_ne_01 : u1 ≠ u01 := fun h ↦ by simpa [u1, u01] using DFunLike.congr_fun h 1
  have hp0_expand : p0 = MvPolynomial.X 0 ^ 2 -
      MvPolynomial.C 2 * MvPolynomial.monomial u01 1 + MvPolynomial.X 1 ^ 2 := by
    have hmul : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 =
        (MvPolynomial.monomial u01 (1 : ℝ) : MvPolynomial (Fin 2) ℝ) := by
      simp [u01, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    calc
      p0 = MvPolynomial.X 0 ^ 2 - 2 * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.X 1 ^ 2 := by dsimp [p0]; ring
      _ = MvPolynomial.X 0 ^ 2 - MvPolynomial.C 2 * MvPolynomial.monomial u01 1 +
          MvPolynomial.X 1 ^ 2 := by
            rw [hmul, show (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 from rfl]
  have hp0_coeff0 : p0.coeff u0 = 1 := by
    rw [hp0_expand]
    simp only [u0, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h0_ne_01.symm, ite_eq_right h0_ne_1.symm]
    ring
  have hp0_coeff1 : p0.coeff u1 = 1 := by
    rw [hp0_expand]
    simp only [u1, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_true]
    rw [ite_eq_right h0_ne_1, ite_eq_right h1_ne_01.symm]
    ring
  have h0_supp : u0 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff0])
  have h1_supp : u1 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff1])
  have hconv : IsConvenientSystem p := by
    rw [isConvenientSystem_iff_exists_axis_monomial]
    intro _ j
    fin_cases j
    · exact ⟨2, by decide, h0_supp⟩
    · exact ⟨2, by decide, h1_supp⟩
  have hnot_khov : ¬ IsKhovanskiiNondegenerateInf p := by
    intro hkhov
    let q1 : Fin 2 → ℝ := fun _ ↦ 1
    let Δ : Set (Fin 2 → ℝ) := exposedMaxFace (systemNewtonPolyhedronInf p) q1
    have hΔ_face : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ :=
      isPolytopeFace_exposedMaxFace (nonempty_systemNewtonPolyhedronInf p)
        (isCompact_systemNewtonPolyhedronInf p) q1
    have h0_not_Δ : (0 : Fin 2 → ℝ) ∉ Δ := by
      intro h0
      have hmem : MvPolynomial.exponentCast u0 ∈ systemNewtonPolyhedronInf p := by
        rw [systemNewtonPolyhedronInf_fin_one]
        exact exponentCast_mem_newtonPolyhedronInf h0_supp
      have hle := h0.2 _ hmem
      have hdot_u0 : dotProduct q1 (MvPolynomial.exponentCast u0) = 2 := by
        rw [dotProduct_single_two]; norm_num [q1]
      rw [dotProduct_zero, hdot_u0] at hle
      linarith
    have hΔ_bdry : Δ ∈ systemNewtonBoundaryInf p := ⟨hΔ_face, h0_not_Δ⟩
    have hsupp_sub : p0.support ⊆ {u0, u1, u01} := fun u hu ↦ by
      by_cases h0 : u = u0
      · simp [h0]
      · by_cases h1 : u = u1
        · simp [h1]
        · by_cases h2 : u = u01
          · simp [h2]
          · exfalso
            apply MvPolynomial.mem_support_iff.mp hu
            rw [hp0_expand]
            simp [u0, u1, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial,
              Ne.symm h0, Ne.symm h1, Ne.symm h2]
    have hcomp_eq :
        systemFaceComponent p Δ hΔ_face 0 = exposedMaxFace (newtonPolyhedronInf p0) q1 :=
      congrFun (systemFaceComponent_exposedMaxFace p q1) 0
    have hpΔ_eq : systemPrincipalPartInf p Δ hΔ_face 0 = p0 := by
      ext u
      rw [systemPrincipalPartInf_apply]
      by_cases hu : u ∈ p0.support
      · rw [coeff_principalPartInf_of_mem p0]
        rw [hcomp_eq]
        have hdot_eq2 : ∀ w ∈ ({u0, u1, u01} : Finset (Fin 2 →₀ ℕ)),
            dotProduct q1 (MvPolynomial.exponentCast w) = 2 := fun w hw ↦ by
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · rw [dotProduct_single_two]; norm_num [q1]
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · rw [dotProduct_single_two]; norm_num [q1]
            · rw [Finset.mem_singleton.mp hw'']
              simp [q1, u01, dotProduct, Fin.sum_univ_two]
              norm_num
        have hsub : p0.exponentSupport ∪ {0} ⊆ {v | dotProduct q1 v ≤ 2} := by
          rintro v (⟨w, hw, rfl⟩ | rfl)
          · exact show dotProduct q1 (MvPolynomial.exponentCast w) ≤ 2 from
              (hdot_eq2 w (hsupp_sub hw)).le
          · simp
        refine ⟨exponentCast_mem_newtonPolyhedronInf hu, fun v hv ↦ ?_⟩
        rw [hdot_eq2 u (hsupp_sub hu)]
        exact convexHull_min hsub (convex_dotProduct_le q1 2) hv
      · by_cases hmem : MvPolynomial.exponentCast u ∈ systemFaceComponent p Δ hΔ_face 0
        · rw [coeff_principalPartInf_of_mem p0 hmem]
        · rw [coeff_principalPartInf_of_notMem p0 hmem, MvPolynomial.notMem_support_iff.mp hu]
    let x : Fin 2 → ℝ := fun _ ↦ 1
    have hx_ne : ∀ j : Fin 2, x j ≠ 0 := fun _ ↦ one_ne_zero
    have hx_zero : ∀ i : Fin 1, MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ_face i) = 0 := by
      intro i; fin_cases i
      change MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ_face 0) = 0
      rw [hpΔ_eq]
      simp [p0, x]
    have hrank : (toricJacobianMatrix (systemPrincipalPartInf p Δ hΔ_face) x).rank = 1 :=
      hkhov Δ hΔ_bdry x hx_ne hx_zero
    have hcomb := (toricJacobianMatrix_rank_eq_iff_forall_comb_eq_zero _ x).mp hrank (fun _ ↦ 1)
      (fun j ↦ by
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hpΔ_eq,
          p0, one_mul, x]
        rw [MvPolynomial.pderiv_pow, sub_eq_add_neg, map_add, map_neg]
        simp)
    exact one_ne_zero (congrFun hcomb 0)
  exact ⟨p, hconv, hnot_khov⟩

end Papers.arxiv_1611_07108
