module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.PlaneCurveGeometry

import PaperLib.AlgebraicGeometry.Variety.AffineZariski
import PaperLib.AlgebraicGeometry.Variety.ProjectiveZariski
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz

/-!
# Zariski Openness of Reduced Irreducible Plane Curves (`arXiv:1604.01936`)

This module proves that the locus `ℒ = planeCurveIrredReducedSet k q` of reduced irreducible
plane curves of degree `q + 1` is open in the projective parameter space
`𝒫 = ℙ k (PlaneCurveMonomial q → k)` with respect to `Projectivization.projZariskiTopology`
(`Thesis.tex:686`) over any algebraically closed field `k`, unconditionally under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1604_01936.isClosed_affineZariski_exists_bihomog_zero`:
  bihomogeneous projective-product (`ℙ(V₁) × ℙ(V₂)`) elimination theorem over an algebraically
  closed field.
- `Papers.arxiv_1604_01936.isOpen_projZariski_planeCurveIrredReducedSet`:
  openness of `planeCurveIrredReducedSet k q` in `Projectivization.projZariskiTopology`.
-/

public section

namespace Papers.arxiv_1604_01936

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

section BihomogeneousElimination

private lemma isWeightedHomogeneous_sumAlgEquiv_map_aeval {ι₁ ι₂ σ K : Type*} [Field K]
    (w : ι₁ ⊕ ι₂ → ℕ × ℕ) (d : ℕ × ℕ) (F : MvPolynomial ((ι₁ ⊕ ι₂) ⊕ σ) K)
    (hF : (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ F).IsWeightedHomogeneous w d) (x : σ → K) :
    (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
      (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ F)).IsWeightedHomogeneous w d := by
  intro m hm
  rw [MvPolynomial.coeff_map] at hm
  exact hF fun h0 ↦ hm (by simp [h0])

private lemma aeval_sumAlgEquiv_map_aeval {ι₁ ι₂ σ K : Type*} [Field K]
    (F : MvPolynomial ((ι₁ ⊕ ι₂) ⊕ σ) K) (z : ι₁ ⊕ ι₂ → K) (x : σ → K) :
    MvPolynomial.aeval z (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
        (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ F)) =
      MvPolynomial.aeval (Sum.elim z x) F := by
  have hcomp :
      (MvPolynomial.aeval z).toRingHom.comp
          ((MvPolynomial.map (MvPolynomial.aeval x).toRingHom).comp
            (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ).toRingHom) =
        (MvPolynomial.aeval (Sum.elim z x)).toRingHom :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun v ↦ by
      rcases v with j | s <;> simp [MvPolynomial.sumAlgEquiv_X_inl,
        MvPolynomial.sumAlgEquiv_X_inr])
  exact RingHom.congr_fun hcomp F

private lemma left_sum_add_right_sum_eq_weight {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (m : (ι₁ ⊕ ι₂) →₀ ℕ) :
    (∑ i : ι₁, m (Sum.inl i), ∑ j : ι₂, m (Sum.inr j)) =
      Finsupp.weight (Sum.elim (fun _ : ι₁ ↦ (1, 0)) (fun _ : ι₂ ↦ (0, 1))) m := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

private lemma bideg_monomial_decomp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    ∀ (N : ℕ) (m : (ι₁ ⊕ ι₂) →₀ ℕ),
      (∑ i : ι₁, m (Sum.inl i) = N) → (∑ j : ι₂, m (Sum.inr j) = N) →
      ∃ (a : Fin N → ι₁) (b : Fin N → ι₂),
        m = ∑ t : Fin N, (Finsupp.single (Sum.inl (a t)) 1 + Finsupp.single (Sum.inr (b t)) 1)
  | 0, m, h1, h2 => by
      refine ⟨Fin.elim0, Fin.elim0, ?_⟩
      ext x
      rcases x with i | j
      · have h0 : m (Sum.inl i) = 0 := by
          have := Finset.single_le_sum (f := fun i' : ι₁ ↦ m (Sum.inl i'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp [h0]
      · have h0 : m (Sum.inr j) = 0 := by
          have := Finset.single_le_sum (f := fun j' : ι₂ ↦ m (Sum.inr j'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega
        simp [h0]
  | N + 1, m, h1, h2 => by
      classical
      have hi_ex : ∃ i₀ : ι₁, 0 < m (Sum.inl i₀) := by
        by_contra! hall
        have hs0 : ∑ i : ι₁, m (Sum.inl i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
        omega
      have hj_ex : ∃ j₀ : ι₂, 0 < m (Sum.inr j₀) := by
        by_contra! hall
        have hs0 : ∑ j : ι₂, m (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨i₀, hi₀⟩ := hi_ex
      obtain ⟨j₀, hj₀⟩ := hj_ex
      let step : (ι₁ ⊕ ι₂) →₀ ℕ :=
        Finsupp.single (Sum.inl i₀) 1 + Finsupp.single (Sum.inr j₀) 1
      let m' : (ι₁ ⊕ ι₂) →₀ ℕ := m - step
      have hm_eq : m' + step = m := by
        ext x; rcases x with i | j
        · by_cases hi : i = i₀
          · subst hi; simp [m', step]; omega
          · simp [m', step, Ne.symm hi]
        · by_cases hj : j = j₀
          · subst hj; simp [m', step]; omega
          · simp [m', step, Ne.symm hj]
      have hs1 : ∑ i : ι₁, step (Sum.inl i) = 1 := by
        simp only [step, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
          Sum.inr_ne_inl, ite_false, add_zero]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro hi; exact (hi (Finset.mem_univ i₀)).elim
      have h1' : ∑ i : ι₁, m' (Sum.inl i) = N := by
        have hadd := congrArg (fun f : (ι₁ ⊕ ι₂) →₀ ℕ ↦ ∑ i : ι₁, f (Sum.inl i)) hm_eq
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hs1, h1] at hadd
        omega
      have hs2 : ∑ j : ι₂, step (Sum.inr j) = 1 := by
        simp only [step, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl_ne_inr,
          ite_false, zero_add, Sum.inr.injEq]
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hj; exact (hj (Finset.mem_univ j₀)).elim
      have h2' : ∑ j : ι₂, m' (Sum.inr j) = N := by
        have hadd := congrArg (fun f : (ι₁ ⊕ ι₂) →₀ ℕ ↦ ∑ j : ι₂, f (Sum.inr j)) hm_eq
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hs2, h2] at hadd
        omega
      obtain ⟨a', b', hm'⟩ := bideg_monomial_decomp N m' h1' h2'
      refine ⟨Fin.cons i₀ a', Fin.cons j₀ b', ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_comm, ← hm', ← hm_eq]

private lemma exists_bideg_coeff_combination {ι₁ ι₂ κ K : Type*} [Field K] [Fintype ι₁]
    [Fintype ι₂] {f : κ → MvPolynomial (ι₁ ⊕ ι₂) K} {d₁ d₂ : κ → ℕ}
    (hf : ∀ α, (f α).IsWeightedHomogeneous
      (Sum.elim (fun _ : ι₁ ↦ (1, 0)) (fun _ : ι₂ ↦ (0, 1))) (d₁ α, d₂ α))
    {p : MvPolynomial (ι₁ ⊕ ι₂) K} {N₁ N₂ : ℕ}
    (hp_hom : p.IsWeightedHomogeneous
      (Sum.elim (fun _ : ι₁ ↦ (1, 0)) (fun _ : ι₂ ↦ (0, 1))) (N₁, N₂))
    (hp : p ∈ Ideal.span (Set.range f)) :
    ∃ (c : κ →₀ MvPolynomial (ι₁ ⊕ ι₂) K),
      (c.sum fun α q ↦ q * f α) = p ∧
      ∀ α, ∀ x ∈ (c α).support,
        (∑ i : ι₁, x (Sum.inl i)) + d₁ α = N₁ ∧ (∑ j : ι₂, x (Sum.inr j)) + d₂ α = N₂ := by
  classical
  let w : ι₁ ⊕ ι₂ → ℕ × ℕ := Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))
  obtain ⟨g, hg⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hp
  let q : κ → MvPolynomial (ι₁ ⊕ ι₂) K := fun α ↦
    ∑ x ∈ (g α).support with
      (∑ i : ι₁, x (Sum.inl i)) + d₁ α = N₁ ∧ (∑ j : ι₂, x (Sum.inr j)) + d₂ α = N₂,
      monomial x ((g α).coeff x)
  have hq0 (α : κ) (hqa : q α ≠ 0) : α ∈ g.support := by
    rw [Finsupp.mem_support_iff]; intro h0; apply hqa
    simp [q, h0]
  let c : κ →₀ MvPolynomial (ι₁ ⊕ ι₂) K := Finsupp.onFinset g.support q hq0
  have hsupp_q : ∀ α, ∀ x ∈ (c α).support,
      (∑ i : ι₁, x (Sum.inl i)) + d₁ α = N₁ ∧ (∑ j : ι₂, x (Sum.inr j)) + d₂ α = N₂ := by
    intro α x hx
    rw [Finsupp.onFinset_apply, mem_support_iff] at hx
    dsimp only [q] at hx
    rw [coeff_sum] at hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Finset.mem_filter] at hy
    rw [coeff_monomial] at hyx
    split_ifs at hyx with hyx_eq
    · subst hyx_eq; exact hy.2
    · exact absurd rfl hyx
  refine ⟨c, ?_, hsupp_q⟩
  ext m
  have hsum_c : (c.sum fun α r ↦ r * f α) = ∑ α ∈ g.support, q α * f α := by
    rw [Finsupp.onFinset_sum _ (fun _ ↦ zero_mul _)]
  rw [hsum_c, ← hg, Finsupp.sum, coeff_sum, coeff_sum]
  by_cases hm : Finsupp.weight w m = (N₁, N₂)
  · have hm1 : ∑ i : ι₁, m (Sum.inl i) = N₁ := by
      have h := congrArg Prod.fst ((left_sum_add_right_sum_eq_weight m).trans hm)
      simpa using h
    have hm2 : ∑ j : ι₂, m (Sum.inr j) = N₂ := by
      have h := congrArg Prod.snd ((left_sum_add_right_sum_eq_weight m).trans hm)
      simpa using h
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hxy_add : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
    by_cases hy0 : (f α).coeff xy.2 = 0
    · simp [hy0]
    · have hy_wt := hf α hy0
      have hy1 : ∑ i : ι₁, xy.2 (Sum.inl i) = d₁ α := by
        have h := congrArg Prod.fst ((left_sum_add_right_sum_eq_weight xy.2).trans hy_wt)
        simpa using h
      have hy2 : ∑ j : ι₂, xy.2 (Sum.inr j) = d₂ α := by
        have h := congrArg Prod.snd ((left_sum_add_right_sum_eq_weight xy.2).trans hy_wt)
        simpa using h
      have hx1 : (∑ i : ι₁, xy.1 (Sum.inl i)) + d₁ α = N₁ := by
        have hsum := congrArg (fun u : (ι₁ ⊕ ι₂) →₀ ℕ ↦ ∑ i : ι₁, u (Sum.inl i)) hxy_add
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hy1, hm1] at hsum
        exact hsum
      have hx2 : (∑ j : ι₂, xy.1 (Sum.inr j)) + d₂ α = N₂ := by
        have hsum := congrArg (fun u : (ι₁ ⊕ ι₂) →₀ ℕ ↦ ∑ j : ι₂, u (Sum.inr j)) hxy_add
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hy2, hm2] at hsum
        exact hsum
      have hcoeff_q : (q α).coeff xy.1 = (g α).coeff xy.1 := by
        by_cases hxg : xy.1 ∈ (g α).support
        · dsimp only [q]; rw [coeff_sum]
          rw [Finset.sum_eq_single xy.1]
          · simp
          · intro z _ hzx; simp [coeff_monomial, hzx]
          · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨hxg, hx1, hx2⟩)).elim
        · have h0 : (g α).coeff xy.1 = 0 := notMem_support_iff.mp hxg
          rw [h0]; dsimp only [q]; rw [coeff_sum]
          exact Finset.sum_eq_zero fun z hz ↦ by
            have hzx : z ≠ xy.1 := fun heq ↦ hxg (heq ▸ (Finset.mem_filter.mp hz).1)
            simp [coeff_monomial, hzx]
      rw [hcoeff_q]
  · have hp_zero : (∑ α ∈ g.support, (g α * f α).coeff m) = 0 := by
      have hp' := congrArg (fun r : MvPolynomial (ι₁ ⊕ ι₂) K ↦ r.coeff m) hg
      rw [Finsupp.sum, coeff_sum] at hp'
      rw [hp']
      exact hp_hom.coeff_eq_zero m hm
    rw [hp_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hxy_add : xy.1 + xy.2 = m := Finset.mem_antidiagonal.mp hxy
    by_cases hx0 : (q α).coeff xy.1 = 0
    · simp [hx0]
    · by_cases hy0 : (f α).coeff xy.2 = 0
      · simp [hy0]
      · exfalso; apply hm
        have hx_mem : xy.1 ∈ (c α).support := by
          rw [Finsupp.onFinset_apply]; exact mem_support_iff.mpr hx0
        obtain ⟨hx1, hx2⟩ := hsupp_q α xy.1 hx_mem
        have hy_wt := hf α hy0
        have hy1 : ∑ i : ι₁, xy.2 (Sum.inl i) = d₁ α := by
          have h := congrArg Prod.fst ((left_sum_add_right_sum_eq_weight xy.2).trans hy_wt)
          simpa using h
        have hy2 : ∑ j : ι₂, xy.2 (Sum.inr j) = d₂ α := by
          have h := congrArg Prod.snd ((left_sum_add_right_sum_eq_weight xy.2).trans hy_wt)
          simpa using h
        rw [← left_sum_add_right_sum_eq_weight m, ← hxy_add]
        ext
        · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hy1, hx1]
        · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, hy2, hx2]

/-- **Bihomogeneous projective-product elimination**: over an algebraically closed field `K`, for
any family of polynomials `F : κ → MvPolynomial ((ι₁ ⊕ ι₂) ⊕ σ) K` bihomogeneous of bidegree
`(d₁ α, d₂ α)` in `ι₁` and `ι₂` (`[Finite ι₁] [Finite ι₂]`), the set of `x : σ → K` having a
simultaneous solution `(u, v)` with `u ≠ 0` and `v ≠ 0` is closed in `affineZariskiTopology`. -/
theorem isClosed_affineZariski_exists_bihomog_zero {ι₁ ι₂ σ κ K : Type*} [Field K]
    [IsAlgClosed K] [Finite ι₁] [Finite ι₂] (F : κ → MvPolynomial ((ι₁ ⊕ ι₂) ⊕ σ) K)
    (d₁ d₂ : κ → ℕ)
    (hF : ∀ α, (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ (F α)).IsWeightedHomogeneous
      (Sum.elim (fun _ : ι₁ ↦ (1, 0)) (fun _ : ι₂ ↦ (0, 1))) (d₁ α, d₂ α)) :
    @IsClosed (σ → K) (affineZariskiTopology K σ)
      { x : σ → K | ∃ (u : ι₁ → K) (v : ι₂ → K), u ≠ 0 ∧ v ≠ 0 ∧
        ∀ α, MvPolynomial.aeval (Sum.elim (Sum.elim u v) x) (F α) = 0 } := by
  classical
  let : Fintype ι₁ := Fintype.ofFinite ι₁
  let : Fintype ι₂ := Fintype.ofFinite ι₂
  let w : ι₁ ⊕ ι₂ → ℕ × ℕ := Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))
  let Mons (N₁ N₂ : ℕ) : Set ((ι₁ ⊕ ι₂) →₀ ℕ) :=
    { m | (∑ i : ι₁, m (Sum.inl i) = N₁) ∧ (∑ j : ι₂, m (Sum.inr j) = N₂) }
  have hMons_fin (N₁ N₂ : ℕ) : (Mons N₁ N₂).Finite := by
    let φ : Mons N₁ N₂ → (ι₁ → Fin (N₁ + 1)) × (ι₂ → Fin (N₂ + 1)) := fun m ↦
      (fun i ↦ ⟨m.1 (Sum.inl i), by
          have := Finset.single_le_sum (f := fun i' : ι₁ ↦ m.1 (Sum.inl i'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have h1 := m.2.1; omega⟩,
        fun j ↦ ⟨m.1 (Sum.inr j), by
          have := Finset.single_le_sum (f := fun j' : ι₂ ↦ m.1 (Sum.inr j'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have h2 := m.2.2; omega⟩)
    have hφ_inj : Function.Injective φ := fun m₁ m₂ hm ↦ Subtype.ext <| Finsupp.ext fun x ↦ by
      rcases x with i | j
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hm) i)
      · exact congrArg Fin.val (congrFun (congrArg Prod.snd hm) j)
    exact Finite.of_injective φ hφ_inj
  let colEquiv (N₁ N₂ : ℕ) : Fin (Nat.card (Mons N₁ N₂)) ≃ Mons N₁ N₂ :=
    let : Fintype (Mons N₁ N₂) := (hMons_fin N₁ N₂).fintype
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := Mons N₁ N₂)).symm).symm
  let RowIdx (N₁ N₂ : ℕ) : Type _ :=
    Σ α : { α : κ // d₁ α ≤ N₁ ∧ d₂ α ≤ N₂ }, Mons (N₁ - d₁ α.1) (N₂ - d₂ α.1)
  let genPoly (N₁ N₂ : ℕ) (γ : RowIdx N₁ N₂) : MvPolynomial (ι₁ ⊕ ι₂) (MvPolynomial σ K) :=
    MvPolynomial.monomial γ.2.1 1 * MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ (F γ.1.1)
  let minorPoly (N₁ N₂ : ℕ) (β : Fin (Nat.card (Mons N₁ N₂)) → RowIdx N₁ N₂) :
      MvPolynomial σ K :=
    (Matrix.of fun j k ↦ (genPoly N₁ N₂ (β j)).coeff (colEquiv N₁ N₂ k).1).det
  let I : Ideal (MvPolynomial σ K) := Ideal.span
    { p : MvPolynomial σ K |
      ∃ (N₁ N₂ : ℕ) (β : Fin (Nat.card (Mons N₁ N₂)) → RowIdx N₁ N₂), p = minorPoly N₁ N₂ β }
  refine isClosed_affineZariski_iff.mpr ⟨I, ?_⟩
  ext x; rw [MvPolynomial.mem_zeroLocus_iff]
  let f : κ → MvPolynomial (ι₁ ⊕ ι₂) K := fun α ↦
    MvPolynomial.map (MvPolynomial.aeval x).toRingHom
      (MvPolynomial.sumAlgEquiv K (ι₁ ⊕ ι₂) σ (F α))
  have hf_hom (α : κ) : (f α).IsWeightedHomogeneous w (d₁ α, d₂ α) :=
    isWeightedHomogeneous_sumAlgEquiv_map_aeval w (d₁ α, d₂ α) (F α) (hF α) x
  have hgen_eval (N₁ N₂ : ℕ) (γ : RowIdx N₁ N₂) :
      MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N₁ N₂ γ) =
        MvPolynomial.monomial γ.2.1 1 * f γ.1.1 := by
    simp [genPoly, f, map_mul, MvPolynomial.map_monomial]
  have hgen_hom (N₁ N₂ : ℕ) (γ : RowIdx N₁ N₂) :
      (MvPolynomial.monomial γ.2.1 (1 : K) * f γ.1.1).IsWeightedHomogeneous w (N₁, N₂) := by
    have hm_wt : Finsupp.weight w γ.2.1 = (N₁ - d₁ γ.1.1, N₂ - d₂ γ.1.1) := by
      rw [← left_sum_add_right_sum_eq_weight]; exact Prod.ext γ.2.2.1 γ.2.2.2
    have hadd : (N₁ - d₁ γ.1.1, N₂ - d₂ γ.1.1) + (d₁ γ.1.1, d₂ γ.1.1) = (N₁, N₂) := by
      have h1 := γ.1.2.1; have h2 := γ.1.2.2; ext <;> dsimp <;> omega
    simpa [hadd] using (MvPolynomial.isWeightedHomogeneous_monomial w γ.2.1 (1 : K) hm_wt).mul
      (hf_hom γ.1.1)
  have hminor_eval (N₁ N₂ : ℕ) (β : Fin (Nat.card (Mons N₁ N₂)) → RowIdx N₁ N₂) :
      MvPolynomial.aeval x (minorPoly N₁ N₂ β) =
        (Matrix.of fun j k ↦ (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
          (genPoly N₁ N₂ (β j))).coeff (colEquiv N₁ N₂ k).1).det := by
    dsimp only [minorPoly]
    change (MvPolynomial.aeval x).toRingHom _ = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun j k ↦ ?_)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp [MvPolynomial.coeff_map]; rfl
  constructor
  · intro hx; rw [Set.mem_ofPred_eq]; by_contra hno; push Not at hno
    have hrad : ∀ p : ι₁ × ι₂,
        (MvPolynomial.X (Sum.inl p.1) * MvPolynomial.X (Sum.inr p.2) : MvPolynomial (ι₁ ⊕ ι₂) K) ∈
          (Ideal.span (Set.range f)).radical := by
      rintro ⟨i, j⟩
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K),
        MvPolynomial.mem_vanishingIdeal_iff]
      intro z hz
      rw [MvPolynomial.mem_zeroLocus_iff] at hz
      have hfu : ∀ α,
          MvPolynomial.aeval (Sum.elim (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr)) x) (F α) = 0 :=
        fun α ↦ by
          have hzα := hz (f α) (Ideal.subset_span ⟨α, rfl⟩)
          have hz_eq : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := funext fun y ↦ by
            cases y <;> rfl
          rwa [hz_eq, ← aeval_sumAlgEquiv_map_aeval]
      have hzero : z ∘ Sum.inl = 0 ∨ z ∘ Sum.inr = 0 := by
        by_contra hnz; push Not at hnz
        obtain ⟨α, hα⟩ := hno (z ∘ Sum.inl) (z ∘ Sum.inr) hnz.1 hnz.2
        exact hα (hfu α)
      rcases hzero with hl | hr
      · rw [map_mul, aeval_X, aeval_X, show z (Sum.inl i) = 0 from congrFun hl i, zero_mul]
      · rw [map_mul, aeval_X, aeval_X, show z (Sum.inr j) = 0 from congrFun hr j, mul_zero]
    choose m_ex hm_ex using fun p : ι₁ × ι₂ ↦ Ideal.mem_radical_iff.mp (hrad p)
    let M : ℕ := (∑ p : ι₁ × ι₂, m_ex p) + 1
    have hmon_mem : ∀ m ∈ Mons M M, MvPolynomial.monomial m (1 : K) ∈ Ideal.span (Set.range f) := by
      intro m hm
      obtain ⟨a, b, hm_sum⟩ := bideg_monomial_decomp M m hm.1 hm.2
      have hne : (Finset.univ : Finset (ι₁ × ι₂)).Nonempty :=
        ⟨(a ⟨0, Nat.succ_pos _⟩, b ⟨0, Nat.succ_pos _⟩), Finset.mem_univ _⟩
      have hpig : ∃ p₀ : ι₁ × ι₂, m_ex p₀ ≤
          (Finset.univ.filter fun t : Fin M ↦ (a t, b t) = p₀).card := by
        by_contra! hall
        have hlt : (∑ p : ι₁ × ι₂, (Finset.univ.filter fun t : Fin M ↦ (a t, b t) = p).card) <
            ∑ p : ι₁ × ι₂, m_ex p :=
          Finset.sum_lt_sum (fun p _ ↦ (hall p).le) ⟨hne.choose, hne.choose_spec, hall _⟩
        have hsum_card :
            (∑ p : ι₁ × ι₂, (Finset.univ.filter fun t : Fin M ↦ (a t, b t) = p).card) = M := by
          have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin M))
            (Finset.univ : Finset (ι₁ × ι₂)) (fun t ↦ (a t, b t))
          simpa using h
        omega
      obtain ⟨p₀, hp₀⟩ := hpig
      let S₀ := Finset.univ.filter fun t : Fin M ↦ (a t, b t) = p₀
      have hmon_eq : (MvPolynomial.monomial m (1 : K) : MvPolynomial (ι₁ ⊕ ι₂) K) =
          ∏ t : Fin M, (MvPolynomial.X (Sum.inl (a t)) * MvPolynomial.X (Sum.inr (b t))) := by
        rw [hm_sum]
        have hstep : ∀ s : Finset (Fin M),
            (MvPolynomial.monomial (∑ t ∈ s, (Finsupp.single (Sum.inl (a t)) 1 +
              Finsupp.single (Sum.inr (b t)) 1)) (1 : K) : MvPolynomial (ι₁ ⊕ ι₂) K) =
              ∏ t ∈ s, (MvPolynomial.X (Sum.inl (a t)) * MvPolynomial.X (Sum.inr (b t))) := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert t s hts ih =>
            rw [Finset.sum_insert hts, Finset.prod_insert hts, ← ih]
            have hadd : (MvPolynomial.X (Sum.inl (a t)) * MvPolynomial.X (Sum.inr (b t)) :
                MvPolynomial (ι₁ ⊕ ι₂) K) =
                MvPolynomial.monomial (Finsupp.single (Sum.inl (a t)) 1 +
                  Finsupp.single (Sum.inr (b t)) 1) 1 := by
              rw [← pow_one (MvPolynomial.X (Sum.inl (a t))),
                ← pow_one (MvPolynomial.X (Sum.inr (b t))),
                X_pow_eq_monomial, X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            rw [hadd, MvPolynomial.monomial_mul_monomial, one_mul]
        exact hstep Finset.univ
      have hdvd : (MvPolynomial.X (Sum.inl p₀.1) * MvPolynomial.X (Sum.inr p₀.2) :
          MvPolynomial (ι₁ ⊕ ι₂) K) ^ (m_ex p₀) ∣ MvPolynomial.monomial m 1 := by
        rw [hmon_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun t : Fin M ↦ (a t, b t) = p₀)
          (fun t ↦ MvPolynomial.X (Sum.inl (a t)) * MvPolynomial.X (Sum.inr (b t)))]
        have hpow_S : (∏ t ∈ Finset.univ.filter (fun t : Fin M ↦ (a t, b t) = p₀),
            (MvPolynomial.X (Sum.inl (a t)) * MvPolynomial.X (Sum.inr (b t)) :
              MvPolynomial (ι₁ ⊕ ι₂) K)) =
            (MvPolynomial.X (Sum.inl p₀.1) * MvPolynomial.X (Sum.inr p₀.2)) ^ S₀.card := by
          rw [← Finset.prod_const]
          refine Finset.prod_congr rfl fun t ht ↦ ?_
          have htp := (Finset.mem_filter.mp ht).2
          simp only [Prod.ext_iff] at htp
          rw [htp.1, htp.2]
        rw [hpow_S]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hp₀) _
      obtain ⟨r, hr⟩ := hdvd
      rw [hr]
      exact Ideal.mul_mem_right r _ (hm_ex p₀)
    let D := Nat.card (Mons M M)
    let coeffVec (p : MvPolynomial (ι₁ ⊕ ι₂) K) : Fin D → K := fun k ↦ p.coeff (colEquiv M M k).1
    let g : RowIdx M M → (Fin D → K) :=
      fun γ ↦ coeffVec (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly M M γ))
    have hspan : Submodule.span K (Set.range g) = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [show v = ∑ k : Fin D, v k • Pi.single k (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      let mk := (colEquiv M M k).1
      have hmk_mem : mk ∈ Mons M M := (colEquiv M M k).2
      have hmk_hom : (MvPolynomial.monomial mk (1 : K)).IsWeightedHomogeneous w (M, M) := by
        refine MvPolynomial.isWeightedHomogeneous_monomial w mk (1 : K) ?_
        rw [← left_sum_add_right_sum_eq_weight]; exact Prod.ext hmk_mem.1 hmk_mem.2
      obtain ⟨c, hc_sum, hc_deg⟩ :=
        exists_bideg_coeff_combination hf_hom hmk_hom (hmon_mem mk hmk_mem)
      let coeffLin : MvPolynomial (ι₁ ⊕ ι₂) K →ₗ[K] (Fin D → K) :=
        { toFun := coeffVec
          map_add' := fun a b ↦ by ext j; simp [coeffVec]
          map_smul' := fun r a ↦ by ext j; simp [coeffVec] }
      have hck := congrArg coeffLin hc_sum
      have hsingle : coeffLin (MvPolynomial.monomial mk (1 : K)) = Pi.single k (1 : K) := by
        ext j; simp only [coeffLin, LinearMap.coe_mk, AddHom.coe_mk, coeffVec, coeff_monomial,
          Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : mk ≠ (colEquiv M M j).1 := fun h ↦
            hjk ((colEquiv M M).injective (Subtype.ext h)).symm
          rw [ite_eq_right hne, ite_eq_right hjk]
      rw [hsingle, Finsupp.sum, map_sum] at hck
      rw [← hck]
      refine Submodule.sum_mem _ fun α hα ↦ ?_
      have hcα : c α = ∑ y ∈ (c α).support, (c α).coeff y • MvPolynomial.monomial y (1 : K) := by
        conv_lhs => rw [MvPolynomial.as_sum (p := c α)]
        exact Finset.sum_congr rfl fun y _ ↦ by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hcα, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun y hy ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      obtain ⟨hy1, hy2⟩ := hc_deg α y hy
      have hd_le : d₁ α ≤ M ∧ d₂ α ≤ M := ⟨by omega, by omega⟩
      have hy_mons : y ∈ Mons (M - d₁ α) (M - d₂ α) := ⟨by omega, by omega⟩
      refine ⟨⟨⟨α, hd_le⟩, ⟨y, hy_mons⟩⟩, ?_⟩
      dsimp only [g]; rw [hgen_eval]; rfl
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent K (Set.range g)
    have hcard : Nat.card s = D := by
      rw [← Module.finrank_eq_nat_card_basis
        (Module.Basis.mk hs_ind (by rw [Subtype.range_coe, hs_span, hspan])),
        Module.finrank_fin_fun]
    have hs_fin : s.Finite := by
      by_cases hD0 : D = 0
      · have : IsEmpty (Fin D) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
        exact Set.Finite.subset (Set.finite_univ : (Set.univ : Set (Fin D → K)).Finite)
          (Set.subset_univ s)
      · let _ : Finite s := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hD0)
        exact Set.toFinite s
    let _ : Fintype s := hs_fin.fintype
    let e : Fin D ≃ s :=
      (Fintype.equivFinOfCardEq (by simp [← Nat.card_eq_fintype_card, hcard])).symm
    choose β hβ using fun j : Fin D ↦ hs_sub (e j).2
    have hlin : LinearIndependent K (fun j : Fin D ↦ g (β j)) := by
      rw [show (fun j : Fin D ↦ g (β j)) = (fun j ↦ ((e j : s) : Fin D → K)) from funext hβ]
      exact hs_ind.comp _ e.injective
    have hdet0 : (Matrix.of fun j k ↦ g (β j) k).det = 0 := by
      have h := hx (minorPoly M M β) (Ideal.subset_span ⟨M, M, β, rfl⟩)
      change MvPolynomial.aeval x (minorPoly M M β) = 0 at h
      rwa [hminor_eval M M β] at h
    obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    have hrel : ∑ j : Fin D, c j • g (β j) = 0 := by
      ext k; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hc_mul k
    exact hc0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hlin c hrel) j)
  · rintro ⟨u, v, hu, hv, hFuv⟩ p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨N₁, N₂, β, rfl⟩ := hp
        rw [hminor_eval N₁ N₂ β]
        let φ : (Fin (Nat.card (Mons N₁ N₂)) → K) →ₗ[K] K :=
          { toFun := fun c ↦ ∑ k : Fin (Nat.card (Mons N₁ N₂)),
              c k * (Finsupp.prod (colEquiv N₁ N₂ k).1 fun t e ↦ Sum.elim u v t ^ e)
            map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun r c ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
        have heval_eq (p : MvPolynomial (ι₁ ⊕ ι₂) K)
            (hp_hom : p.IsWeightedHomogeneous w (N₁, N₂)) :
            MvPolynomial.aeval (Sum.elim u v) p =
              φ (fun k ↦ p.coeff (colEquiv N₁ N₂ k).1) := by
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
          have hp_sum : p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
          conv_lhs => rw [hp_sum, map_sum]
          have hterm : ∀ m ∈ p.support,
              MvPolynomial.aeval (Sum.elim u v) (monomial m (p.coeff m)) =
                p.coeff m * (Finsupp.prod m fun t e ↦ Sum.elim u v t ^ e) := fun m _ ↦ by
            rw [aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
          rw [Finset.sum_congr rfl hterm]
          let _ : Fintype (Mons N₁ N₂) := (hMons_fin N₁ N₂).fintype
          have hsub : p.support ⊆ Finset.univ.image (fun k : Fin (Nat.card (Mons N₁ N₂)) ↦
              (colEquiv N₁ N₂ k).1) := fun m hm ↦ by
            have hm_wt := hp_hom (mem_support_iff.mp hm)
            have hm_mons : m ∈ Mons N₁ N₂ := by
              rw [← left_sum_add_right_sum_eq_weight] at hm_wt
              exact ⟨congrArg Prod.fst hm_wt, congrArg Prod.snd hm_wt⟩
            refine Finset.mem_image.mpr ⟨(colEquiv N₁ N₂).symm ⟨m, hm_mons⟩,
              Finset.mem_univ _, congrArg Subtype.val ((colEquiv N₁ N₂).apply_symm_apply _)⟩
          rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [notMem_support_iff.mp hm])]
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact (colEquiv N₁ N₂).injective (Subtype.ext hab)
        have hker (j : Fin (Nat.card (Mons N₁ N₂))) :
            φ (fun k ↦ (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
              (genPoly N₁ N₂ (β j))).coeff (colEquiv N₁ N₂ k).1) = 0 := by
          rw [hgen_eval, ← heval_eq _ (hgen_hom N₁ N₂ (β j)), map_mul, aeval_sumAlgEquiv_map_aeval,
            hFuv (β j).1.1, mul_zero]
        let A : Matrix (Fin (Nat.card (Mons N₁ N₂))) (Fin (Nat.card (Mons N₁ N₂))) K :=
          Matrix.of fun j k ↦ (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
            (genPoly N₁ N₂ (β j))).coeff (colEquiv N₁ N₂ k).1
        change A.det = 0
        refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hlin ↦ ?_
        have hspan_top : Submodule.span K (Set.range A.row) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_fin_fun])
        have hφ0 : φ = 0 := by
          ext k
          change φ (Pi.single (k : Fin (Nat.card (Mons N₁ N₂))) (1 : K)) = 0
          have hk_mem : (Pi.single (k : Fin (Nat.card (Mons N₁ N₂))) (1 : K)) ∈
              Submodule.span K (Set.range A.row) := by
            rw [hspan_top]; trivial
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hk_mem
          obtain ⟨c, hc⟩ := hk_mem
          rw [← hc, Finsupp.sum, map_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [map_smul, show φ (A.row j) = 0 from hker j, smul_zero]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
        let m₀ : (ι₁ ⊕ ι₂) →₀ ℕ :=
          Finsupp.single (Sum.inl i₀) N₁ + Finsupp.single (Sum.inr j₀) N₂
        have hm₀_mons : m₀ ∈ Mons N₁ N₂ := by
          refine ⟨?_, ?_⟩ <;> simp [m₀, Finsupp.single_apply]
        let k₀ : Fin (Nat.card (Mons N₁ N₂)) := (colEquiv N₁ N₂).symm ⟨m₀, hm₀_mons⟩
        have hval : ∑ k : Fin (Nat.card (Mons N₁ N₂)),
            (Pi.single k₀ (1 : K) : Fin (Nat.card (Mons N₁ N₂)) → K) k *
              (Finsupp.prod (colEquiv N₁ N₂ k).1 fun t e ↦ Sum.elim u v t ^ e) = 0 :=
          LinearMap.congr_fun hφ0 (Pi.single k₀ (1 : K))
        rw [Finset.sum_eq_single k₀
          (fun k _ hk ↦ by rw [Pi.single_eq_of_ne hk, zero_mul])
          (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hval
        simp only [Pi.single_eq_same, one_mul, k₀, Equiv.apply_symm_apply] at hval
        have hprod0 : (Finsupp.prod m₀ fun t e ↦ Sum.elim u v t ^ e) = u i₀ ^ N₁ * v j₀ ^ N₂ := by
          dsimp only [m₀]
          rw [Finsupp.prod_add_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [pow_add])]
          simp [Finsupp.prod_single_index]
        rw [hprod0] at hval
        exact mul_ne_zero (pow_ne_zero N₁ hi₀) (pow_ne_zero N₂ hj₀) hval
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul _ _ _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

end BihomogeneousElimination

section IrredReducedOpen

private def PlaneCurveMonomialOfDeg (a : ℕ) : Type :=
  { J : Fin 3 → ℕ // J 0 + J 1 + J 2 = a }

private noncomputable instance instFintypePlaneCurveMonomialOfDeg (a : ℕ) :
    Fintype (PlaneCurveMonomialOfDeg a) := by
  let φ : PlaneCurveMonomialOfDeg a → (Fin 3 → Fin (a + 1)) := fun J i ↦
    ⟨J.1 i, by have h := J.2; fin_cases i <;> dsimp <;> omega⟩
  have hfin : Finite (PlaneCurveMonomialOfDeg a) :=
    Finite.of_injective φ fun J₁ J₂ h ↦ Subtype.ext <| funext fun i ↦
      congrArg Fin.val (congrFun h i)
  exact Fintype.ofFinite _

private lemma nonempty_planeCurveMonomialOfDeg (a : ℕ) : Nonempty (PlaneCurveMonomialOfDeg a) :=
  ⟨⟨![a, 0, 0], by simp⟩⟩

private noncomputable def homogPlaneExp {a : ℕ} (J : PlaneCurveMonomialOfDeg a) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm J.1

private lemma homogPlaneExp_apply {a : ℕ} (J : PlaneCurveMonomialOfDeg a) (i : Fin 3) :
    homogPlaneExp J i = J.1 i := rfl

private lemma homogPlaneExp_injective {a : ℕ} :
    Function.Injective (homogPlaneExp (a := a)) := fun _ _ h ↦
  Subtype.ext <| funext fun i ↦ congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) h

private lemma degree_homogPlaneExp {a : ℕ} (J : PlaneCurveMonomialOfDeg a) :
    (homogPlaneExp J).degree = a := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  change J.1 0 + J.1 1 + J.1 2 = a
  exact J.2

private noncomputable def homogPlaneForm {k : Type*} [CommSemiring k] (a : ℕ) :
    (PlaneCurveMonomialOfDeg a → k) →ₗ[k] MvPolynomial (Fin 3) k where
  toFun u := ∑ J : PlaneCurveMonomialOfDeg a, MvPolynomial.monomial (homogPlaneExp J) (u J)
  map_add' u₁ u₂ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, smul_monomial, Finset.smul_sum, RingHom.id_apply]

private lemma coeff_homogPlaneForm {k : Type*} [CommSemiring k] (a : ℕ)
    (u : PlaneCurveMonomialOfDeg a → k) (J : PlaneCurveMonomialOfDeg a) :
    (homogPlaneForm a u).coeff (homogPlaneExp J) = u J := by
  dsimp only [homogPlaneForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coeff_sum, Finset.sum_eq_single J]
  · simp
  · intro J' _ hJ'
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h ↦ (hJ' (homogPlaneExp_injective h)).elim
  · intro hm; exact (hm (Finset.mem_univ J)).elim

private lemma homogPlaneForm_injective {k : Type*} [CommSemiring k] (a : ℕ) :
    Function.Injective (homogPlaneForm (k := k) a) := fun u₁ u₂ h ↦ funext fun J ↦ by
  have hc := congrArg (fun f : MvPolynomial (Fin 3) k ↦ f.coeff (homogPlaneExp J)) h
  rwa [coeff_homogPlaneForm, coeff_homogPlaneForm] at hc

private lemma homogPlaneForm_isHomogeneous {k : Type*} [CommSemiring k] (a : ℕ)
    (u : PlaneCurveMonomialOfDeg a → k) : (homogPlaneForm a u).IsHomogeneous a := by
  dsimp only [homogPlaneForm, LinearMap.coe_mk, AddHom.coe_mk]
  exact IsHomogeneous.sum _ _ _ fun J _ ↦
    isHomogeneous_monomial (u J) (degree_homogPlaneExp J)

private lemma exists_homogPlaneForm_of_isHomogeneous {k : Type*} [CommSemiring k] {a : ℕ}
    {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous a) :
    ∃ u : PlaneCurveMonomialOfDeg a → k, homogPlaneForm a u = f := by
  refine ⟨fun J ↦ f.coeff (homogPlaneExp J), ?_⟩
  ext m; by_cases hm : m.degree = a
  · let J : PlaneCurveMonomialOfDeg a := ⟨fun i ↦ m i, by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hm; exact hm⟩
    have hm_eq : homogPlaneExp J = m := by ext i; rfl
    rw [← hm_eq, coeff_homogPlaneForm]
  · dsimp only [homogPlaneForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [coeff_sum]
    have h1 : f.coeff m = 0 := by
      by_contra h0; apply hm
      rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hf h0
    rw [h1]
    refine Finset.sum_eq_zero fun J _ ↦ by
      rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun heq ↦
        (hm (by rw [← heq, degree_homogPlaneExp])).elim

private lemma finsupp_degree_add {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  rw [Finsupp.degree_eq_weight_one, map_add]

private lemma isHomogeneous_factors_of_mul {σ k : Type*} [Field k] {d : ℕ}
    {F G H : MvPolynomial σ k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) (hmul : F = G * H) :
    G.IsHomogeneous G.totalDegree ∧ H.IsHomogeneous H.totalDegree ∧
      G.totalDegree + H.totalDegree = d := by
  classical
  have hG0 : G ≠ 0 := fun h0 ↦ hF0 (by simp [hmul, h0])
  have hH0 : H ≠ 0 := fun h0 ↦ hF0 (by simp [hmul, h0])
  have hdeg_sum : G.totalDegree + H.totalDegree = d := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hG0 hH0, ← hmul, hF.totalDegree hF0]
  have hm_deg_le {p : MvPolynomial σ k} {m : σ →₀ ℕ} (hm : m ∈ p.support) :
      m.degree ≤ p.totalDegree := by
    change m.sum (fun _ e ↦ e) ≤ p.totalDegree
    exact MvPolynomial.le_totalDegree hm
  have min_comp (p : MvPolynomial σ k) (hp0 : p ≠ 0) :
      ∃ i₀ : ℕ, (∀ m ∈ p.support, i₀ ≤ m.degree) ∧
        (∑ m ∈ p.support with m.degree = i₀, MvPolynomial.monomial m (p.coeff m)) ≠ 0 := by
    have hne : (p.support.image Finsupp.degree).Nonempty :=
      (MvPolynomial.support_nonempty.mpr hp0).image _
    let i₀ := (p.support.image Finsupp.degree).min' hne
    obtain ⟨m₀, hm₀, hm₀_deg⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    refine ⟨i₀, fun m hm ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm), fun hsum0 ↦ ?_⟩
    have hc0 := congrArg (fun q : MvPolynomial σ k ↦ q.coeff m₀) hsum0
    rw [coeff_sum, show (0 : MvPolynomial σ k).coeff m₀ = 0 from by simp,
      Finset.sum_eq_single m₀] at hc0
    · rw [coeff_monomial, ite_eq_left rfl] at hc0
      exact (mem_support_iff.mp hm₀) hc0
    · intro m _ hmm₀; rw [coeff_monomial, ite_eq_right hmm₀]
    · intro hnm; exact (hnm (Finset.mem_filter.mpr ⟨hm₀, hm₀_deg⟩)).elim
  obtain ⟨i₀, hi₀_le, hG₀_ne⟩ := min_comp G hG0
  obtain ⟨j₀, hj₀_le, hH₀_ne⟩ := min_comp H hH0
  let G₀ := ∑ m ∈ G.support with m.degree = i₀, MvPolynomial.monomial m (G.coeff m)
  let H₀ := ∑ m ∈ H.support with m.degree = j₀, MvPolynomial.monomial m (H.coeff m)
  have hG₀_hom : G₀.IsHomogeneous i₀ :=
    IsHomogeneous.sum _ _ _ fun m hm ↦
      isHomogeneous_monomial (G.coeff m) (Finset.mem_filter.mp hm).2
  have hH₀_hom : H₀.IsHomogeneous j₀ :=
    IsHomogeneous.sum _ _ _ fun m hm ↦
      isHomogeneous_monomial (H.coeff m) (Finset.mem_filter.mp hm).2
  obtain ⟨n, hn⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hG₀_ne hH₀_ne)
  have hn_deg : n.degree = i₀ + j₀ := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact (hG₀_hom.mul hH₀_hom) (mem_support_iff.mp hn)
  have hcoeff_G₀ (x : σ →₀ ℕ) :
      G₀.coeff x = if x ∈ G.support ∧ x.degree = i₀ then G.coeff x else 0 := by
    dsimp only [G₀]; rw [coeff_sum]
    by_cases hx : x ∈ G.support ∧ x.degree = i₀
    · rw [ite_eq_left hx, Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; rw [coeff_monomial, ite_eq_right hyx]
      · intro hnm; exact (hnm (Finset.mem_filter.mpr hx)).elim
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [coeff_monomial, ite_eq_right_iff]
      intro hyx; subst hyx; exact (hx (Finset.mem_filter.mp hy)).elim
  have hcoeff_H₀ (y : σ →₀ ℕ) :
      H₀.coeff y = if y ∈ H.support ∧ y.degree = j₀ then H.coeff y else 0 := by
    dsimp only [H₀]; rw [coeff_sum]
    by_cases hy : y ∈ H.support ∧ y.degree = j₀
    · rw [ite_eq_left hy, Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; rw [coeff_monomial, ite_eq_right hzy]
      · intro hnm; exact (hnm (Finset.mem_filter.mpr hy)).elim
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      rw [coeff_monomial, ite_eq_right_iff]
      intro hzy; subst hzy; exact (hy (Finset.mem_filter.mp hz)).elim
  have hcoeff_eq : F.coeff n = (G₀ * H₀).coeff n := by
    rw [hmul, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hdeg_xy : xy.1.degree + xy.2.degree = i₀ + j₀ := by
      rw [← finsupp_degree_add, Finset.mem_antidiagonal.mp hxy, hn_deg]
    rw [hcoeff_G₀, hcoeff_H₀]
    by_cases hx0 : G.coeff xy.1 = 0
    · simp [hx0]
    · by_cases hy0 : H.coeff xy.2 = 0
      · simp [hy0]
      · have hx_mem : xy.1 ∈ G.support := mem_support_iff.mpr hx0
        have hy_mem : xy.2 ∈ H.support := mem_support_iff.mpr hy0
        have hx_le := hi₀_le xy.1 hx_mem
        have hy_le := hj₀_le xy.2 hy_mem
        have hx_deg : xy.1.degree = i₀ := by omega
        have hy_deg : xy.2.degree = j₀ := by omega
        simp [hx_mem, hy_mem, hx_deg, hy_deg]
  have hnF : F.coeff n ≠ 0 := by
    rw [hcoeff_eq]; exact mem_support_iff.mp hn
  have hn_d : n.degree = d := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]; exact hF hnF
  have hi₀j₀ : i₀ + j₀ = d := hn_deg.symm.trans hn_d
  obtain ⟨m₁, hm₁⟩ := MvPolynomial.support_nonempty.mpr hG0
  obtain ⟨m₂, hm₂⟩ := MvPolynomial.support_nonempty.mpr hH0
  have hi₀_le_tot : i₀ ≤ G.totalDegree := (hi₀_le m₁ hm₁).trans (hm_deg_le hm₁)
  have hj₀_le_tot : j₀ ≤ H.totalDegree := (hj₀_le m₂ hm₂).trans (hm_deg_le hm₂)
  have hi₀_eq : i₀ = G.totalDegree := by omega
  have hj₀_eq : j₀ = H.totalDegree := by omega
  refine ⟨fun {m} hm ↦ ?_, fun {m} hm ↦ ?_, hdeg_sum⟩
  · have hm_mem : m ∈ G.support := mem_support_iff.mpr hm
    have h1 := hi₀_le m hm_mem
    have h2 := hm_deg_le hm_mem
    have hm_deg : Finsupp.weight (1 : σ → ℕ) m = m.degree := by
      rw [Finsupp.degree_eq_weight_one]; rfl
    rw [hm_deg]; omega
  · have hm_mem : m ∈ H.support := mem_support_iff.mpr hm
    have h1 := hj₀_le m hm_mem
    have h2 := hm_deg_le hm_mem
    have hm_deg : Finsupp.weight (1 : σ → ℕ) m = m.degree := by
      rw [Finsupp.degree_eq_weight_one]; rfl
    rw [hm_deg]; omega

private lemma isUnit_mvPolynomial_iff_totalDegree_zero {σ k : Type*} [Field k]
    {G : MvPolynomial σ k} (hG0 : G ≠ 0) : IsUnit G ↔ G.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨c, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    simp
  · intro hd
    have hGeq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
    have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG0 (by rw [hGeq, h0, map_zero])
    rw [hGeq]
    exact (IsUnit.mk0 _ hc0).map MvPolynomial.C

private def factorLocus (k : Type*) [Field k] (q a : ℕ) :
    Set (ℙ k (PlaneCurveMonomial q → k)) :=
  { P | ∃ G H : MvPolynomial (Fin 3) k,
    G.IsHomogeneous a ∧ H.IsHomogeneous (q + 1 - a) ∧ G ≠ 0 ∧ H ≠ 0 ∧
      planeCurveForm q P.rep = G * H }

private lemma compl_planeCurveIrredReducedSet_eq_biUnion (k : Type*) [Field k] (q : ℕ) :
    (planeCurveIrredReducedSet k q)ᶜ = ⋃ a ∈ Finset.Icc 1 q, factorLocus k q a := by
  ext P
  simp only [Set.mem_compl_iff, mem_planeCurveIrredReducedSet_iff, Set.mem_iUnion,
    Finset.mem_Icc, exists_prop]
  let F := planeCurveForm q P.rep
  have hF0 : F ≠ 0 := fun h0 ↦
    P.rep_ne_zero (planeCurveForm_injective q (by simpa [F] using h0))
  have hF_hom : F.IsHomogeneous (q + 1) := isHomogeneous_planeCurveForm q P.rep
  have hF_nu : ¬ IsUnit F := fun hu ↦ by
    have hdeg := (isUnit_mvPolynomial_iff_totalDegree_zero hF0).mp hu
    rw [hF_hom.totalDegree hF0] at hdeg
    omega
  rw [show (Irreducible F ∧ Squarefree F) ↔ Irreducible F from
    ⟨And.left, fun h ↦ ⟨h, h.squarefree⟩⟩]
  constructor
  · intro hnirr
    rw [irreducible_iff] at hnirr
    push Not at hnirr
    obtain ⟨G, H, hmul, hG_nu, hH_nu⟩ := hnirr hF_nu
    have hG0 : G ≠ 0 := fun h0 ↦ hF0 (by simp [hmul, h0])
    have hH0 : H ≠ 0 := fun h0 ↦ hF0 (by simp [hmul, h0])
    obtain ⟨hG_hom, hH_hom, hdeg_sum⟩ := isHomogeneous_factors_of_mul hF_hom hF0 hmul
    have hG_pos : 1 ≤ G.totalDegree := by
      by_contra hlt
      exact hG_nu ((isUnit_mvPolynomial_iff_totalDegree_zero hG0).mpr (by omega))
    have hH_pos : 1 ≤ H.totalDegree := by
      by_contra hlt
      exact hH_nu ((isUnit_mvPolynomial_iff_totalDegree_zero hH0).mpr (by omega))
    refine ⟨G.totalDegree, ⟨hG_pos, by omega⟩, G, H, hG_hom, ?_, hG0, hH0, hmul⟩
    rwa [show q + 1 - G.totalDegree = H.totalDegree by omega]
  · rintro ⟨a, ⟨ha1, haq⟩, G, H, hG_hom, hH_hom, hG0, hH0, hmul⟩ hirr
    have hG_nu : ¬ IsUnit G := fun hu ↦ by
      have hdeg := (isUnit_mvPolynomial_iff_totalDegree_zero hG0).mp hu
      rw [hG_hom.totalDegree hG0] at hdeg
      omega
    have hH_nu : ¬ IsUnit H := fun hu ↦ by
      have hdeg := (isUnit_mvPolynomial_iff_totalDegree_zero hH0).mp hu
      rw [hH_hom.totalDegree hH0] at hdeg
      omega
    exact (hirr.isUnit_or_isUnit hmul).elim hG_nu hH_nu

private noncomputable def mulPoly (k : Type*) [CommSemiring k] (q a b : ℕ)
    (J : PlaneCurveMonomial q) :
    MvPolynomial ((PlaneCurveMonomialOfDeg a ⊕ PlaneCurveMonomialOfDeg b) ⊕
      PlaneCurveMonomial q) k :=
  ∑ A : PlaneCurveMonomialOfDeg a, ∑ B : PlaneCurveMonomialOfDeg b,
    if ∀ r : Fin 3, A.1 r + B.1 r = J.val r then
      MvPolynomial.X (Sum.inl (Sum.inl A)) * MvPolynomial.X (Sum.inl (Sum.inr B))
    else 0

private lemma aeval_mulPoly {k : Type*} [CommRing k] {q a b : ℕ} (_hab : a + b = q + 1)
    (u : PlaneCurveMonomialOfDeg a → k) (v : PlaneCurveMonomialOfDeg b → k)
    (x : PlaneCurveMonomial q → k) (J : PlaneCurveMonomial q) :
    MvPolynomial.aeval (Sum.elim (Sum.elim u v) x) (mulPoly k q a b J) =
      (homogPlaneForm a u * homogPlaneForm b v).coeff (planeCurveMonomialExp J) := by
  classical
  dsimp only [mulPoly]
  simp only [map_sum, apply_ite (MvPolynomial.aeval (Sum.elim (Sum.elim u v) x)), map_mul,
    aeval_X, Sum.elim_inl, map_zero]
  dsimp only [homogPlaneForm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, coeff_sum, coeff_monomial]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  have heq : homogPlaneExp A + homogPlaneExp B = planeCurveMonomialExp J ↔
      ∀ r : Fin 3, A.1 r + B.1 r = J.val r := by
    rw [Finsupp.ext_iff]
    exact forall_congr' fun r ↦ by
      simp only [Finsupp.coe_add, Pi.add_apply, homogPlaneExp_apply, planeCurveMonomialExp_apply]
  by_cases h1 : ∀ r : Fin 3, A.1 r + B.1 r = J.val r
  · have h2 : homogPlaneExp A + homogPlaneExp B = planeCurveMonomialExp J := heq.mpr h1
    rw [ite_eq_left h1, ite_eq_left h2]; rfl
  · have h2 : homogPlaneExp A + homogPlaneExp B ≠ planeCurveMonomialExp J :=
      fun h ↦ h1 (heq.mp h)
    rw [ite_eq_right h1, ite_eq_right h2]

private lemma planeCurveForm_rep_mk' {k : Type*} [Field k] (q : ℕ)
    {ξ : PlaneCurveMonomial q → k} (hξ : ξ ≠ 0) :
    ∃ u : kˣ, planeCurveForm q (Projectivization.mk k ξ hξ).rep =
      MvPolynomial.C u.1 * planeCurveForm q ξ := by
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp (Projectivization.mk k ξ hξ).mk_rep
  let u : kˣ := Units.mk0 a fun h0 ↦
    (Projectivization.mk k ξ hξ).rep_ne_zero (by rw [← ha, h0, zero_smul])
  refine ⟨u, ?_⟩
  rw [show (Projectivization.mk k ξ hξ).rep = u.1 • ξ from ha.symm,
    map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma isClosed_projZariski_factorLocus {k : Type*} [Field k] [IsAlgClosed k]
    {q a : ℕ} (haq : a ≤ q) :
    @IsClosed (ℙ k (PlaneCurveMonomial q → k))
      (Projectivization.projZariskiTopology k (PlaneCurveMonomial q))
      (factorLocus k q a) := by
  classical
  let b := q + 1 - a
  have hab : a + b = q + 1 := by omega
  let ι₁ := PlaneCurveMonomialOfDeg a
  let ι₂ := PlaneCurveMonomialOfDeg b
  let σ := PlaneCurveMonomial q
  let F : σ × σ → MvPolynomial ((ι₁ ⊕ ι₂) ⊕ σ) k := fun JK ↦
    MvPolynomial.X (Sum.inr JK.1) * mulPoly k q a b JK.2 -
      MvPolynomial.X (Sum.inr JK.2) * mulPoly k q a b JK.1
  let w : ι₁ ⊕ ι₂ → ℕ × ℕ := Sum.elim (fun _ ↦ (1, 0)) (fun _ ↦ (0, 1))
  have hF_hom : ∀ JK : σ × σ,
      (MvPolynomial.sumAlgEquiv k (ι₁ ⊕ ι₂) σ (F JK)).IsWeightedHomogeneous w (1, 1) := by
    have hmul_hom (J : σ) :
        (MvPolynomial.sumAlgEquiv k (ι₁ ⊕ ι₂) σ (mulPoly k q a b J)).IsWeightedHomogeneous
          w (1, 1) := by
      dsimp only [mulPoly]
      rw [map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun A _ ↦ ?_
      rw [map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun B _ ↦ ?_
      split_ifs
      · rw [map_mul, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inl]
        have hA : (X (Sum.inl A) : MvPolynomial (ι₁ ⊕ ι₂) (MvPolynomial σ k)).IsWeightedHomogeneous
            w (1, 0) :=
          isWeightedHomogeneous_X _ _ _
        have hB : (X (Sum.inr B) : MvPolynomial (ι₁ ⊕ ι₂) (MvPolynomial σ k)).IsWeightedHomogeneous
            w (0, 1) :=
          isWeightedHomogeneous_X _ _ _
        simpa using hA.mul hB
      · rw [map_zero]
        exact isWeightedHomogeneous_zero _ _ _
    intro ⟨J, K⟩
    dsimp only [F]
    have hJ : (C (X J) : MvPolynomial (ι₁ ⊕ ι₂) (MvPolynomial σ k)).IsWeightedHomogeneous
        w (0, 0) :=
      isWeightedHomogeneous_C w (X J)
    have hK : (C (X K) : MvPolynomial (ι₁ ⊕ ι₂) (MvPolynomial σ k)).IsWeightedHomogeneous
        w (0, 0) :=
      isWeightedHomogeneous_C w (X K)
    have h1 : (MvPolynomial.sumAlgEquiv k (ι₁ ⊕ ι₂) σ
        (MvPolynomial.X (Sum.inr J) * mulPoly k q a b K)).IsWeightedHomogeneous w (1, 1) := by
      rw [map_mul, MvPolynomial.sumAlgEquiv_X_inr]
      simpa using hJ.mul (hmul_hom K)
    have h2 : (MvPolynomial.sumAlgEquiv k (ι₁ ⊕ ι₂) σ
        (MvPolynomial.X (Sum.inr K) * mulPoly k q a b J)).IsWeightedHomogeneous w (1, 1) := by
      rw [map_mul, MvPolynomial.sumAlgEquiv_X_inr]
      simpa using hK.mul (hmul_hom J)
    rw [map_sub]
    exact h1.sub h2
  have hclosed_aff :=
    isClosed_affineZariski_exists_bihomog_zero F (fun _ ↦ 1) (fun _ ↦ 1) hF_hom
  have hcone_eq :
      Projectivization.affineCone (factorLocus k q a) =
        { x : σ → k | ∃ (u : ι₁ → k) (v : ι₂ → k), u ≠ 0 ∧ v ≠ 0 ∧
          ∀ JK : σ × σ, MvPolynomial.aeval (Sum.elim (Sum.elim u v) x) (F JK) = 0 } := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Projectivization.zero_mem_affineCone, true_iff]
      obtain ⟨A₀⟩ := nonempty_planeCurveMonomialOfDeg a
      obtain ⟨B₀⟩ := nonempty_planeCurveMonomialOfDeg b
      refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 A₀),
        fun h0 ↦ one_ne_zero (congrFun h0 B₀), fun ⟨J, K⟩ ↦ ?_⟩
      simp [F]
    · rw [Projectivization.mem_affineCone_iff_mk_mem hx0, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨G, H, hG_hom, hH_hom, hG0, hH0, hGH⟩
        obtain ⟨ua, hua⟩ := planeCurveForm_rep_mk' q hx0
        have hG' : (MvPolynomial.C ua⁻¹.1 * G).IsHomogeneous a := by
          simpa [zero_add] using (isHomogeneous_C (Fin 3) ua⁻¹.1).mul hG_hom
        have hG'_mul : planeCurveForm q x = (MvPolynomial.C ua⁻¹.1 * G) * H := by
          have h1 := congrArg (MvPolynomial.C ua⁻¹.1 * ·) hGH
          rw [hua, ← mul_assoc, ← C_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, C_1,
            one_mul] at h1
          simpa [mul_assoc] using h1
        obtain ⟨u, hu⟩ := exists_homogPlaneForm_of_isHomogeneous hG'
        obtain ⟨v, hv⟩ :=
          exists_homogPlaneForm_of_isHomogeneous (show H.IsHomogeneous b from hH_hom)
        have hu0 : u ≠ 0 := fun h0 ↦ hG0 <| by
          have hCu : MvPolynomial.C ua⁻¹.1 * G = 0 := by rw [← hu, h0, map_zero]
          have h1 := congrArg (MvPolynomial.C ua.1 * ·) hCu
          simpa [← mul_assoc, ← C_mul] using h1
        have hv0 : v ≠ 0 := fun h0 ↦ hH0 (by rw [← hv, h0, map_zero])
        refine ⟨u, v, hu0, hv0, fun ⟨J, K⟩ ↦ ?_⟩
        dsimp only [F]
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inr, Sum.elim_inr,
          aeval_mulPoly hab, aeval_mulPoly hab, hu, hv, ← hG'_mul,
          coeff_planeCurveForm, coeff_planeCurveForm]
        ring
      · rintro ⟨u, v, hu0, hv0, hF_zero⟩
        let G := homogPlaneForm a u
        let H := homogPlaneForm b v
        have hG_hom : G.IsHomogeneous a := homogPlaneForm_isHomogeneous a u
        have hH_hom : H.IsHomogeneous b := homogPlaneForm_isHomogeneous b v
        have hG0 : G ≠ 0 := fun h0 ↦ hu0 (homogPlaneForm_injective a (by simpa [G] using h0))
        have hH0 : H ≠ 0 := fun h0 ↦ hv0 (homogPlaneForm_injective b (by simpa [H] using h0))
        have hGH0 : G * H ≠ 0 := mul_ne_zero hG0 hH0
        have hGH_hom : (G * H).IsHomogeneous (q + 1) := by
          simpa [hab] using hG_hom.mul hH_hom
        let y : σ → k := fun J ↦ (G * H).coeff (planeCurveMonomialExp J)
        have hy_form : planeCurveForm q y = G * H := by
          obtain ⟨y', hy'⟩ := exists_planeCurveForm_of_isHomogeneous hGH_hom
          have hy_eq : y = y' := funext fun J ↦ by
            simp only [y, ← hy', coeff_planeCurveForm]
          rw [hy_eq, hy']
        have hy0 : y ≠ 0 := fun h0 ↦ hGH0 (by rw [← hy_form, h0, map_zero])
        obtain ⟨J₀, hJ₀⟩ := Function.ne_iff.mp hx0
        obtain ⟨K₀, hK₀⟩ := Function.ne_iff.mp hy0
        have hrel (J K : σ) : x J * y K = x K * y J := by
          have h0 := hF_zero (J, K)
          dsimp only [F] at h0
          rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inr, Sum.elim_inr,
            aeval_mulPoly hab, aeval_mulPoly hab] at h0
          exact sub_eq_zero.mp h0
        have hyJ₀ : y J₀ ≠ 0 := fun h0 ↦ by
          have h := hrel J₀ K₀
          rw [h0, mul_zero] at h
          exact mul_ne_zero hJ₀ hK₀ h
        let c : kˣ := Units.mk0 (y J₀ / x J₀) (div_ne_zero hyJ₀ hJ₀)
        have hy_smul : y = c.1 • x := funext fun K ↦ by
          have h := hrel J₀ K
          change y K = (y J₀ / x J₀) * x K
          rw [div_mul_eq_mul_div, eq_div_iff hJ₀, mul_comm (y K), h, mul_comm]
        obtain ⟨ua, hua⟩ := planeCurveForm_rep_mk' q hx0
        refine ⟨MvPolynomial.C (ua.1 * c⁻¹.1) * G, H, ?_, hH_hom, ?_, hH0, ?_⟩
        · simpa [zero_add] using (isHomogeneous_C (Fin 3) (ua.1 * c⁻¹.1)).mul hG_hom
        · exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr (Units.ne_zero (ua * c⁻¹))) hG0
        · rw [hua, mul_assoc (MvPolynomial.C (ua.1 * c⁻¹.1)), ← hy_form, hy_smul, map_smul,
            Algebra.smul_def, MvPolynomial.algebraMap_eq, C_mul, mul_assoc (MvPolynomial.C ua.1),
            ← mul_assoc (MvPolynomial.C c⁻¹.1), ← C_mul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, C_1, one_mul]
  exact Projectivization.isClosed_projZariski_iff_isClosed_affineCone.mpr (hcone_eq ▸ hclosed_aff)

/-- **Openness of `ℒ = planeCurveIrredReducedSet k q`** (`Thesis.tex:686`): over any
algebraically closed field `k`, the locus of reduced irreducible plane curves of degree `q + 1`
is Zariski open in `𝒫 = ℙ k (PlaneCurveMonomial q → k)` (`Projectivization.projZariskiTopology`),
unconditionally under standard Lean axioms. -/
theorem isOpen_projZariski_planeCurveIrredReducedSet {k : Type*} [Field k] [IsAlgClosed k]
    (q : ℕ) :
    @IsOpen (ℙ k (PlaneCurveMonomial q → k))
      (Projectivization.projZariskiTopology k (PlaneCurveMonomial q))
      (planeCurveIrredReducedSet k q) := by
  let _ : TopologicalSpace (ℙ k (PlaneCurveMonomial q → k)) :=
    Projectivization.projZariskiTopology k (PlaneCurveMonomial q)
  rw [← isClosed_compl_iff, compl_planeCurveIrredReducedSet_eq_biUnion]
  exact isClosed_biUnion_finset fun a ha ↦
    isClosed_projZariski_factorLocus (Finset.mem_Icc.mp ha).2

end IrredReducedOpen

end Papers.arxiv_1604_01936
