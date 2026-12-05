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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1611_07108.NewtonKhovanskii

import PaperLib.Analysis.AnalyticOMinimality.PowerField.PuiseuxWitness
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Papers.arxiv_1611_07108.Preliminaries
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-!
# Asymptotic Palais–Smale Emptiness for Convenient Khovanskii Non-Degenerate Maps

This module proves the asymptotic Palais–Smale vanishing theorem for convenient, Khovanskii
non-degenerate polynomial maps (Đinh–Hà–Phạm, *Math. Program.* 147 (2014), Theorem 3.2; cited in
Section 4 of `arXiv:1611.07108`), together with a non-degenerate joint satisfiability witness.

## Main declarations

* `Papers.arxiv_1611_07108.not_exists_palaisSmale_seq_of_convenient_khovanskii`:
  proof under standard Lean axioms that $\widetilde{K}_\infty(F) = \emptyset$ for
  every convenient, Khovanskii non-degenerate polynomial system $p : \mathrm{Fin}\,m \to
  \mathbb{R}[X_0, \ldots, X_{n-1}]$ with $1 \le m$.
* `Papers.arxiv_1611_07108.exists_convenient_khovanskiiNondegenerateInf_quadratic`:
  joint satisfiability witness $F(x_0, x_1) = (x_0^2 + x_1^2 + 1, x_0^2 + 2 x_1^2)$ satisfying
  `IsConvenientSystem`, `IsKhovanskiiNondegenerateInf`, and empty asymptotic Palais–Smale set.

## Source correspondence

* `MAPR-D-17-00181_R2.tex`, Section 4, proof of Corollary 4.3 at line 746
  (`\cite[Theorem~3.2]{Dinh2014-2}`): `not_exists_palaisSmale_seq_of_convenient_khovanskii`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1611_07108

private lemma exists_puiseux_witness_vec {N : ℕ} {S : Set ((Unit ⊕ Fin N) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S)
    (hex : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ z : Fin N → ℝ, Sum.elim (fun _ ↦ r) z ∈ S) :
    ∃ z : Fin N → ℝ → ℝ, (∀ l, Real.IsPuiseuxAtZero (z l)) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, Sum.elim (fun _ ↦ r) (fun l ↦ z l r) ∈ S := by
  induction N with
  | zero =>
    refine ⟨Fin.elim0, fun l ↦ l.elim0, ?_⟩
    filter_upwards [hex] with r ⟨z, hz⟩
    convert hz using 1
    ext (⟨⟩ | l)
    · rfl
    · exact l.elim0
  | succ N ih =>
    let e : (Unit ⊕ Fin N) ⊕ Unit ≃ Unit ⊕ Fin (N + 1) :=
      { toFun := fun k ↦ match k with
          | Sum.inl (Sum.inl ()) => Sum.inl ()
          | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
          | Sum.inr () => Sum.inr (Fin.last N)
        invFun := fun k ↦ match k with
          | Sum.inl () => Sum.inl (Sum.inl ())
          | Sum.inr j => if hj : j.val < N then Sum.inl (Sum.inr ⟨j.val, hj⟩) else Sum.inr ()
        left_inv := fun k ↦ by
          rcases k with (⟨⟩ | i) | ⟨⟩
          · rfl
          · simp [Fin.val_castSucc, i.isLt]
          · simp
        right_inv := fun k ↦ by
          rcases k with ⟨⟩ | j
          · rfl
          · by_cases hj : j.val < N
            · simp [hj]
            · have hj2 := j.isLt
              have hlast : j = Fin.last N := Fin.ext (show j.val = N by omega)
              subst hlast; simp }
    let S' : Set (((Unit ⊕ Fin N) ⊕ Unit) → ℝ) := (fun w ↦ w ∘ e.symm) ⁻¹' S
    have hS' : TauCeti.IsSemialgebraic S' := hS.preimage_comp e.symm
    let projS : Set ((Unit ⊕ Fin N) → ℝ) :=
      (fun w : ((Unit ⊕ Fin N) ⊕ Unit) → ℝ ↦ w ∘ Sum.inl) '' S'
    have hprojS : TauCeti.IsSemialgebraic projS := by
      convert hS'.image_comp_inl using 1
    have hex_proj : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ z₀ : Fin N → ℝ, Sum.elim (fun _ ↦ r) z₀ ∈ projS := by
      filter_upwards [hex] with r ⟨z, hz⟩
      refine ⟨fun i ↦ z i.castSucc,
        Sum.elim (Sum.elim (fun _ ↦ r) (fun i ↦ z i.castSucc)) (fun _ ↦ z (Fin.last N)), ?_, rfl⟩
      change (Sum.elim (Sum.elim (fun _ ↦ r) (fun i ↦ z i.castSucc))
        (fun _ ↦ z (Fin.last N)) ∘ e.symm) ∈ S
      convert hz using 1
      ext (⟨⟩ | j)
      · rfl
      · dsimp [e]
        split_ifs with hj
        · rfl
        · have hj2 := j.isLt
          have hlast : j = Fin.last N := Fin.ext (show j.val = N by omega)
          subst hlast; rfl
    obtain ⟨z₀, hz₀_puis, hz₀_ev⟩ := ih hprojS hex_proj
    let eBase : Fin (1 + N) ≃ Unit ⊕ Fin N :=
      (finSumFinEquiv.symm).trans (Equiv.sumCongr (Equiv.equivPUnit (Fin 1)) (Equiv.refl (Fin N)))
    let S'' : Set ((Fin (1 + N) ⊕ Unit) → ℝ) :=
      (fun w ↦ w ∘ Equiv.sumCongr eBase.symm (Equiv.refl Unit)) ⁻¹' S'
    have hS'' : TauCeti.IsSemialgebraic S'' :=
      hS'.preimage_comp (Equiv.sumCongr eBase.symm (Equiv.refl Unit))
    let g : Fin (1 + N) → ℝ → ℝ := fun k r ↦
      match eBase k with
      | Sum.inl () => r
      | Sum.inr i => z₀ i r
    have hg_puis : ∀ k, Real.IsPuiseuxAtZero (g k) := fun k ↦ by
      dsimp only [g]
      rcases eBase k with ⟨⟩ | i
      · exact Real.isPuiseuxAtZero_id
      · exact hz₀_puis i
    have hex_last : ∀ᶠ r : ℝ in 𝓝[>] 0,
        ∃ y : ℝ, Sum.elim (fun k ↦ g k r) (fun _ ↦ y) ∈ S'' := by
      filter_upwards [hz₀_ev] with r ⟨w, hwS', hw_eq⟩
      refine ⟨w (Sum.inr ()), ?_⟩
      change (Sum.elim (fun k ↦ g k r) (fun _ ↦ w (Sum.inr ())) ∘
        Equiv.sumCongr eBase.symm (Equiv.refl Unit)) ∈ S'
      convert hwS' using 1
      ext (u | ⟨⟩)
      · have hu := congrFun hw_eq u
        simp only [Function.comp_apply] at hu
        rw [hu]
        rcases u with ⟨⟩ | i <;> simp [g]
      · rfl
    obtain ⟨y, hy_puis, hy_ev⟩ := Real.exists_puiseux_witness_of_semialgebraic hS'' hg_puis hex_last
    refine ⟨Fin.snoc z₀ y, fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hy_puis
      · simpa using hz₀_puis i
    · filter_upwards [hy_ev] with r hr
      change ((Sum.elim (fun k ↦ g k r) (fun _ ↦ y r) ∘
        Equiv.sumCongr eBase.symm (Equiv.refl Unit)) ∘ e.symm) ∈ S at hr
      convert hr using 1
      ext (⟨⟩ | j)
      · simp [e, g]
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [e]
        · simp [e, g, Fin.val_castSucc, i.isLt]

private lemma tendsto_rpow_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun r : ℝ ↦ r ^ α) 0 := continuousAt_id.rpow_const (Or.inr hα.le)
  simpa [Real.zero_rpow hα.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma nonneg_of_tendsto_div_rpow_of_bounded {f : ℝ → ℝ} {q : ℚ} {c B : ℝ}
    (hc : c ≠ 0) (htend : Tendsto (fun r : ℝ ↦ f r / r ^ (q : ℝ)) (𝓝[>] 0) (𝓝 c))
    (hbdd : ∀ᶠ r : ℝ in 𝓝[>] 0, |f r| ≤ B) :
    (0 : ℝ) ≤ (q : ℝ) := by
  by_contra hneg
  push Not at hneg
  have hpow0 : Tendsto (fun r : ℝ ↦ B * r ^ (-(q : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_pos (neg_pos.mpr hneg))
  have hle : ∀ᶠ r : ℝ in 𝓝[>] 0, |f r / r ^ (q : ℝ)| ≤ B * r ^ (-(q : ℝ)) := by
    filter_upwards [hbdd, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hr0 _),
      div_le_iff₀ (Real.rpow_pos_of_pos hr0 _), mul_assoc, ← Real.rpow_add hr0, neg_add_cancel,
      Real.rpow_zero, mul_one]
    exact hr
  exact (abs_pos.mpr hc).not_ge (le_of_tendsto_of_tendsto htend.abs hpow0 hle)

private lemma dotProduct_finset_sum_right {n : ℕ} {ι : Type*} (w : Fin n → ℝ) (s : Finset ι)
    (f : ι → (Fin n → ℝ)) :
    dotProduct w (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct w (f i) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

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

private lemma tendsto_rpow_mul_of_tendsto_div_rpow {f : ℝ → ℝ} {α γ c : ℝ}
    (htend : Tendsto (fun r : ℝ ↦ f r / r ^ α) (𝓝[>] 0) (𝓝 c)) (hle : 0 ≤ α + γ) :
    Tendsto (fun r : ℝ ↦ r ^ γ * f r) (𝓝[>] 0) (𝓝 (if α + γ = 0 then c else 0)) := by
  have heq : (fun r : ℝ ↦ r ^ γ * f r) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ (f r / r ^ α) * r ^ (α + γ) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
    rw [Real.rpow_add hr0]
    have hpos : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr0 α).ne'
    field_simp [hpos]
  refine Tendsto.congr' heq.symm ?_
  rcases eq_or_lt_of_le hle with heq0 | hpos
  · simp only [← heq0, ↓reduceIte, Real.rpow_zero, mul_one]
    exact htend
  · rw [ite_eq_right hpos.ne']
    simpa using htend.mul (tendsto_rpow_pos hpos)

/-- **Asymptotic Palais–Smale Emptiness for Convenient Khovanskii Non-Degenerate Polynomial Maps**:
for `1 ≤ m` and any polynomial system `p : Fin m → MvPolynomial (Fin n) ℝ` that is convenient and
Khovanskii non-degenerate at infinity, the Palais–Smale value set at infinity
`\widetilde{K}_\infty(F)` is empty — no sequence `x_k ∈ ℝ^n` satisfies `‖x_k‖ → +∞`, `F(x_k) → t`,
and `\nu_F(x_k) → 0`. -/
theorem not_exists_palaisSmale_seq_of_convenient_khovanskii {n m : ℕ} (hm : 1 ≤ m)
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (hconv : IsConvenientSystem p) (hkhov : IsKhovanskiiNondegenerateInf p) :
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (p i)
    ¬ ∃ (t : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n)),
      Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
      Tendsto (fun k ↦ F (x k)) atTop (𝓝 t) ∧
      Tendsto (fun k ↦ sInf ((fun lam : Fin m → ℝ ↦
        ‖∑ i : Fin m, lam i • gradient (fun y ↦ F y i) (x k)‖) ''
          {lam : Fin m → ℝ | ∑ i : Fin m, |lam i| = 1})) atTop (𝓝 0) := by
  classical
  intro F ⟨t, x, hx_norm, hx_F, hx_nu⟩
  have hm_pos : 0 < m := hm
  let i0_m : Fin m := ⟨0, hm_pos⟩
  -- Step 1: Compactness of the ℓ¹-unit sphere gives exact multipliers λ^k.
  let S1 : Set (Fin m → ℝ) := {lam | ∑ i : Fin m, |lam i| = 1}
  have hS1_ne : S1.Nonempty := by
    refine ⟨Pi.single i0_m 1, ?_⟩
    change ∑ i : Fin m, |(Pi.single i0_m (1 : ℝ) : Fin m → ℝ) i| = 1
    rw [Finset.sum_eq_single i0_m]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro hnot; exact absurd (Finset.mem_univ i0_m) hnot
  have hS1_closed : IsClosed S1 :=
    isClosed_eq (by fun_prop) continuous_const
  have hS1_bdd : Bornology.IsBounded S1 := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun lam hlam ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : |lam i| ≤ ∑ l : Fin m, |lam l| :=
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (lam l)) (Finset.mem_univ i)
    have hsum1 : ∑ l : Fin m, |lam l| = 1 := hlam
    rw [Real.norm_eq_abs, ← hsum1]
    exact hle
  have hS1_comp : IsCompact S1 := Metric.isCompact_of_isClosed_isBounded hS1_closed hS1_bdd
  have hlam_ex : ∀ k : ℕ, ∃ lam ∈ S1,
      ‖∑ i : Fin m, lam i • gradient (fun y ↦ F y i) (x k)‖ =
        sInf ((fun mu : Fin m → ℝ ↦
          ‖∑ i : Fin m, mu i • gradient (fun y ↦ F y i) (x k)‖) '' S1) := by
    intro k
    let φ : (Fin m → ℝ) → ℝ := fun mu ↦ ‖∑ i : Fin m, mu i • gradient (fun y ↦ F y i) (x k)‖
    have hφ_cont : ContinuousOn φ S1 := by fun_prop
    obtain ⟨lam, hlamS1, hlam_min⟩ := hS1_comp.exists_isMinOn hS1_ne hφ_cont
    refine ⟨lam, hlamS1, le_antisymm ?_ ?_⟩
    · refine le_csInf (hS1_ne.image φ) ?_
      rintro _ ⟨mu, hmu, rfl⟩
      exact hlam_min hmu
    · exact csInf_le ⟨0, by rintro _ ⟨mu, _, rfl⟩; exact norm_nonneg _⟩ ⟨lam, hlamS1, rfl⟩
  choose lam hlam_S1 hlam_eq using hlam_ex
  have hgrad_tendsto :
      Tendsto (fun k ↦ ‖∑ i : Fin m, lam k i • gradient (fun y ↦ F y i) (x k)‖) atTop (𝓝 0) := by
    simpa only [hlam_eq] using hx_nu
  -- Express component gradients as polynomial partial derivatives.
  have hgrad_coord : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin m),
      gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ F z i) y =
        WithLp.toLp 2 fun j : Fin n ↦ MvPolynomial.eval y.ofLp (MvPolynomial.pderiv j (p i)) :=
    fun y i ↦ gradient_mvPolynomial_eval (p i) y
  -- Step 2: Semialgebraic Puiseux witness selection at infinity (parameter r > 0).
  let X_r : MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ := MvPolynomial.X (Sum.inl ())
  let X_u : Fin n → MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    fun j ↦ MvPolynomial.X (Sum.inr (Fin.castAdd (m + m) j))
  let X_mu : Fin m → MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    fun i ↦ MvPolynomial.X (Sum.inr (Fin.natAdd n (Fin.castAdd m i)))
  let X_s : Fin m → MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    fun i ↦ MvPolynomial.X (Sum.inr (Fin.natAdd n (Fin.natAdd m i)))
  let P_norm : MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    X_r ^ 2 * ∑ j : Fin n, X_u j ^ 2
  let P_F : Fin m → MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    fun i ↦ MvPolynomial.rename
      (fun j : Fin n ↦ (Sum.inr (Fin.castAdd (m + m) j) : Unit ⊕ Fin (n + (m + m)))) (p i) -
      MvPolynomial.C (t i)
  let P_G : Fin n → MvPolynomial (Unit ⊕ Fin (n + (m + m))) ℝ :=
    fun j ↦ ∑ i : Fin m, X_mu i *
      MvPolynomial.rename
        (fun l : Fin n ↦ (Sum.inr (Fin.castAdd (m + m) l) : Unit ⊕ Fin (n + (m + m))))
        (MvPolynomial.pderiv j (p i))
  let S : Set ((Unit ⊕ Fin (n + (m + m))) → ℝ) :=
    {w | 1 ≤ MvPolynomial.eval w P_norm} ∩
    (⋂ i : Fin m, {w | MvPolynomial.eval w (P_F i ^ 2) ≤ MvPolynomial.eval w (X_r ^ 2)}) ∩
    (⋂ j : Fin n, {w | MvPolynomial.eval w (P_G j ^ 2) ≤ MvPolynomial.eval w (X_r ^ 2)}) ∩
    ((⋂ i : Fin m, {w | 0 ≤ MvPolynomial.eval w (X_s i)} ∩
      {w | MvPolynomial.eval w (X_s i ^ 2) = MvPolynomial.eval w (X_mu i ^ 2)}) ∩
      {w | MvPolynomial.eval w (∑ i : Fin m, X_s i) = 1})
  have hS_sa : TauCeti.IsSemialgebraic S := by
    have hsa1 : TauCeti.IsSemialgebraic {w | 1 ≤ MvPolynomial.eval w P_norm} := by
      simpa using TauCeti.isSemialgebraic_eval_le 1 P_norm
    have hsa2 : TauCeti.IsSemialgebraic
        (⋂ i : Fin m, {w | MvPolynomial.eval w (P_F i ^ 2) ≤ MvPolynomial.eval w (X_r ^ 2)}) :=
      TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_le _ _
    have hsa3 : TauCeti.IsSemialgebraic
        (⋂ j : Fin n, {w | MvPolynomial.eval w (P_G j ^ 2) ≤ MvPolynomial.eval w (X_r ^ 2)}) :=
      TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_le _ _
    have hsa4 : TauCeti.IsSemialgebraic
        (⋂ i : Fin m, {w | 0 ≤ MvPolynomial.eval w (X_s i)} ∩
          {w | MvPolynomial.eval w (X_s i ^ 2) = MvPolynomial.eval w (X_mu i ^ 2)}) :=
      TauCeti.IsSemialgebraic.iInter fun _ ↦
        (TauCeti.isSemialgebraic_eval_nonneg _).inter (TauCeti.isSemialgebraic_eval_eq _ _)
    have hsa5 : TauCeti.IsSemialgebraic {w | MvPolynomial.eval w (∑ i : Fin m, X_s i) = 1} := by
      simpa using TauCeti.isSemialgebraic_eval_eq (∑ i : Fin m, X_s i) 1
    exact ((hsa1.inter hsa2).inter hsa3).inter (hsa4.inter hsa5)
  have hex_S : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∃ z : Fin (n + (m + m)) → ℝ, Sum.elim (fun _ ↦ r) z ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h1 : ∀ᶠ k : ℕ in atTop, r⁻¹ ≤ ‖x k‖ :=
      hx_norm.eventually (Filter.mem_atTop r⁻¹)
    have h2 : ∀ᶠ k : ℕ in atTop, ‖F (x k) - t‖ < r :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hx_F).eventually (Iio_mem_nhds hr)
    have h3 : ∀ᶠ k : ℕ in atTop,
        ‖∑ i : Fin m, lam k i • gradient (fun y ↦ F y i) (x k)‖ < r :=
      hgrad_tendsto.eventually (Iio_mem_nhds hr)
    obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
    let z : Fin (n + (m + m)) → ℝ :=
      Fin.append (x k).ofLp (Fin.append (lam k) (fun i ↦ |lam k i|))
    have hz_u : ∀ j : Fin n, z (Fin.castAdd (m + m) j) = (x k) j :=
      fun j ↦ Fin.append_left _ _ j
    have hz_mu : ∀ i : Fin m, z (Fin.natAdd n (Fin.castAdd m i)) = lam k i := fun i ↦ by
      dsimp only [z]
      rw [Fin.append_right, Fin.append_left]
    have hz_s : ∀ i : Fin m, z (Fin.natAdd n (Fin.natAdd m i)) = |lam k i| := fun i ↦ by
      dsimp only [z]
      rw [Fin.append_right, Fin.append_right]
    have hrename_eval : ∀ q : MvPolynomial (Fin n) ℝ,
        MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ r) z)
          (MvPolynomial.rename
            (fun l : Fin n ↦ (Sum.inr (Fin.castAdd (m + m) l) : Unit ⊕ Fin (n + (m + m)))) q) =
          MvPolynomial.eval (x k).ofLp q := by
      intro q
      rw [MvPolynomial.eval_rename]
      refine congrArg (fun f ↦ MvPolynomial.eval f q) ?_
      funext l
      exact hz_u l
    refine ⟨z, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · simp only [Set.mem_ofPred_eq, P_norm, X_r, X_u, map_mul, map_pow, map_sum,
        MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hz_u]
      rw [← EuclideanSpace.real_norm_sq_eq (x k)]
      have hr_mul : 1 ≤ r * ‖x k‖ := by rwa [inv_le_iff_one_le_mul₀ hr, mul_comm] at hk1
      nlinarith
    · simp only [mem_iInter, Set.mem_ofPred_eq, P_F, X_r, map_pow, map_sub, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Sum.elim_inl, hrename_eval]
      intro i
      have hi_r : |(F (x k) i) - t i| ≤ r := by
        have hsq : ((F (x k)).ofLp i - t.ofLp i) ^ 2 ≤ ‖F (x k) - t‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (f := fun l ↦ ((F (x k) - t).ofLp l) ^ 2)
            (fun l _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have hsq_r : ((F (x k)).ofLp i - t.ofLp i) ^ 2 ≤ r ^ 2 :=
          hsq.trans (sq_le_sq' (by linarith [norm_nonneg (F (x k) - t)]) hk2.le)
        exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_r hr.le)
      exact sq_le_sq.mpr (by rwa [abs_of_pos hr])
    · simp only [mem_iInter, Set.mem_ofPred_eq, P_G, X_r, X_mu, map_pow, map_sum, map_mul,
        MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, hz_mu, hrename_eval]
      intro j
      let Gvec : EuclideanSpace ℝ (Fin n) :=
        ∑ i : Fin m, lam k i • gradient (fun y ↦ F y i) (x k)
      have hGj : Gvec j = ∑ i : Fin m,
          lam k i * MvPolynomial.eval (x k).ofLp (MvPolynomial.pderiv j (p i)) := by
        simp [Gvec, hgrad_coord, Finset.sum_apply]
      rw [← hGj]
      have hsq : Gvec j ^ 2 ≤ ‖Gvec‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun l ↦ (Gvec.ofLp l) ^ 2)
          (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hsq.trans (sq_le_sq' (by linarith [norm_nonneg Gvec]) hk3.le)
    · simp only [mem_iInter, mem_inter_iff, Set.mem_ofPred_eq, X_s, X_mu, map_pow,
        MvPolynomial.eval_X, Sum.elim_inr, hz_s, hz_mu]
      exact fun i ↦ ⟨abs_nonneg _, sq_abs _⟩
    · simp only [Set.mem_ofPred_eq, X_s, map_sum, MvPolynomial.eval_X, Sum.elim_inr, hz_s]
      exact hlam_S1 k
  obtain ⟨z, hz_puis, hz_ev⟩ := exists_puiseux_witness_vec hS_sa hex_S
  let u : Fin n → ℝ → ℝ := fun j r ↦ z (Fin.castAdd (m + m) j) r
  let mu : Fin m → ℝ → ℝ := fun i r ↦ z (Fin.natAdd n (Fin.castAdd m i)) r
  have hu_puis : ∀ j, Real.IsPuiseuxAtZero (u j) := fun j ↦ hz_puis _
  have hmu_puis : ∀ i, Real.IsPuiseuxAtZero (mu i) := fun i ↦ hz_puis _
  -- Extract curve properties from membership in S.
  have hrename_z : ∀ (q : MvPolynomial (Fin n) ℝ) (r : ℝ),
      MvPolynomial.eval (Sum.elim (fun _ : Unit ↦ r) (fun l ↦ z l r))
        (MvPolynomial.rename
          (fun l : Fin n ↦ (Sum.inr (Fin.castAdd (m + m) l) : Unit ⊕ Fin (n + (m + m)))) q) =
        MvPolynomial.eval (fun j ↦ u j r) q := by
    intro q r
    rw [MvPolynomial.eval_rename]
    rfl
  have hu_norm_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 1 ≤ r ^ 2 * ∑ j : Fin n, (u j r) ^ 2 := by
    filter_upwards [hz_ev] with r hr
    have h := hr.1.1.1
    simpa [P_norm, X_r, X_u, u] using h
  have hF_ev : ∀ i : Fin m, ∀ᶠ r : ℝ in 𝓝[>] 0,
      |MvPolynomial.eval (fun j ↦ u j r) (p i) - t i| ≤ r := by
    intro i
    filter_upwards [hz_ev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have h : (MvPolynomial.eval (fun j ↦ u j r) (p i) - t i) ^ 2 ≤ r ^ 2 := by
      have hi := mem_iInter.mp hr.1.1.2 i
      simpa [P_F, X_r, hrename_z] using hi
    exact abs_le.mpr (abs_le_of_sq_le_sq' h hr0.le)
  have hG_ev : ∀ j : Fin n, ∀ᶠ r : ℝ in 𝓝[>] 0,
      |∑ i : Fin m,
        mu i r * MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i))| ≤ r := by
    intro j
    filter_upwards [hz_ev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    have h : (∑ i : Fin m, mu i r *
        MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i))) ^ 2 ≤ r ^ 2 := by
      have hj := mem_iInter.mp hr.1.2 j
      simpa [P_G, X_r, X_mu, mu, hrename_z] using hj
    exact abs_le.mpr (abs_le_of_sq_le_sq' h hr0.le)
  have hmu_S1_ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∑ i : Fin m, |mu i r| = 1 := by
    filter_upwards [hz_ev] with r hr
    have hsum : ∑ i : Fin m, z (Fin.natAdd n (Fin.natAdd m i)) r = 1 := by
      simpa [X_s] using hr.2.2
    have habs : ∀ i : Fin m, z (Fin.natAdd n (Fin.natAdd m i)) r = |mu i r| := by
      intro i
      have hi := mem_iInter.mp hr.2.1 i
      have hnn : 0 ≤ z (Fin.natAdd n (Fin.natAdd m i)) r := by simpa [X_s] using hi.1
      have hsq : (z (Fin.natAdd n (Fin.natAdd m i)) r) ^ 2 = (mu i r) ^ 2 := by
        simpa [X_s, X_mu, mu] using hi.2
      have heq_abs : |z (Fin.natAdd n (Fin.natAdd m i)) r| = |mu i r| :=
        (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      rwa [abs_of_nonneg hnn] at heq_abs
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (habs i).symm
  -- Step 3: Coordinate Puiseux valuations of u_j and Newton weight vector q.
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ u j =ᶠ[𝓝[>] 0] 0
  have hu_zero : ∀ j : Fin n, j ∉ J → u j =ᶠ[𝓝[>] 0] 0 := by
    intro j hj
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hu_exp : ∀ j : Fin n, ∃ (α : ℚ) (c : ℝ),
      (j ∈ J → c ≠ 0 ∧ Tendsto (fun r : ℝ ↦ u j r / r ^ (α : ℝ)) (𝓝[>] 0) (𝓝 c)) ∧
      (j ∉ J → α = 0 ∧ c = 1) := by
    intro j
    by_cases hj : j ∈ J
    · have hne : ¬ u j =ᶠ[𝓝[>] 0] 0 := (Finset.mem_filter.mp hj).2
      obtain ⟨α, c, hc, htend⟩ := (hu_puis j).tendsto_div_rpow hne
      exact ⟨α, c, fun _ ↦ ⟨hc, htend⟩, fun hnot ↦ absurd hj hnot⟩
    · exact ⟨0, 1, fun hmem ↦ absurd hmem hj, fun _ ↦ ⟨rfl, rfl⟩⟩
  choose α c hα_in hα_out using hu_exp
  have hc_ne : ∀ j : Fin n, c j ≠ 0 := fun j ↦ by
    by_cases hj : j ∈ J
    · exact (hα_in j hj).1
    · rw [(hα_out j hj).2]; exact one_ne_zero
  -- Because r^2 ∑ u_j(r)^2 ≥ 1 near 0⁺, there exists j₀ ∈ J with α j₀ < 0.
  have hex_neg_α : ∃ j₀ ∈ J, α j₀ < 0 := by
    by_contra! hall_nonneg
    have hlim0 : ∀ j : Fin n, Tendsto (fun r : ℝ ↦ r ^ 2 * (u j r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      intro j
      by_cases hj : j ∈ J
      · have hα0 : (0 : ℝ) ≤ (α j : ℝ) := by exact_mod_cast hall_nonneg j hj
        have h1 : Tendsto (fun r : ℝ ↦ r * u j r) (𝓝[>] 0) (𝓝 0) := by
          have ht := tendsto_rpow_mul_of_tendsto_div_rpow (γ := 1) (hα_in j hj).2 (by linarith)
          have hne0 : (α j : ℝ) + 1 ≠ 0 := by linarith
          simpa [Real.rpow_one, hne0] using ht
        have hsq : (fun r : ℝ ↦ r ^ 2 * (u j r) ^ 2) = fun r ↦ (r * u j r) ^ 2 := by
          ext r; ring
        rw [hsq]
        simpa using h1.pow 2
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hu_zero j hj] with r hr
        simp [hr]
    have hsum0 : Tendsto (fun r : ℝ ↦ r ^ 2 * ∑ j : Fin n, (u j r) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun r : ℝ ↦ r ^ 2 * ∑ j : Fin n, (u j r) ^ 2) =
          fun r ↦ ∑ j : Fin n, r ^ 2 * (u j r) ^ 2 := by
        ext r; rw [Finset.mul_sum]
      rw [heq]
      simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hlim0 j)
    have hge1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum0 hu_norm_ev
    linarith
  obtain ⟨j₀, hj₀_J, hα_j₀_neg⟩ := hex_neg_α
  -- Construct the Newton weight vector q : Fin n → ℝ with a large negative penalty -M off J.
  let Dmax : ℝ := ∑ i : Fin m, ((p i).totalDegree : ℝ) + 1
  let Qsum : ℝ := ∑ j ∈ J, |(α j : ℝ)| + 1
  let M : ℝ := Dmax * Qsum + 1
  let q : Fin n → ℝ := fun j ↦ if j ∈ J then -(α j : ℝ) else -M
  have hq_j₀_pos : 0 < q j₀ := by
    have : (α j₀ : ℝ) < 0 := by exact_mod_cast hα_j₀_neg
    simp [q, hj₀_J, this]
  -- Define the exposed face Δ of systemNewtonPolyhedronInf p cut out by q.
  let Δ : Set (Fin n → ℝ) := exposedMaxFace (systemNewtonPolyhedronInf p) q
  have hΔ_face : IsPolytopeFace (systemNewtonPolyhedronInf p) Δ :=
    isPolytopeFace_exposedMaxFace (nonempty_systemNewtonPolyhedronInf p)
      (isCompact_systemNewtonPolyhedronInf p) q
  let Δi : Fin m → Set (Fin n → ℝ) := fun i ↦ exposedMaxFace (newtonPolyhedronInf (p i)) q
  have hcomp_eq : systemFaceComponent p Δ hΔ_face = Δi :=
    systemFaceComponent_exposedMaxFace p q
  -- For each i, let d_i be the maximum of dotProduct q on newtonPolyhedronInf (p i).
  have hd_ex : ∀ i : Fin m, ∃ d : ℝ, (∃ v ∈ Δi i, dotProduct q v = d) ∧
      (∀ v ∈ newtonPolyhedronInf (p i), dotProduct q v ≤ d) ∧
      (∀ v ∈ newtonPolyhedronInf (p i), v ∈ Δi i ↔ dotProduct q v = d) := by
    intro i
    have hface_i : IsPolytopeFace (newtonPolyhedronInf (p i)) (Δi i) :=
      isPolytopeFace_exposedMaxFace (nonempty_newtonPolyhedronInf (p i))
        (isCompact_newtonPolyhedronInf (p i)) q
    obtain ⟨v₀, hv₀⟩ := hface_i.nonempty
    refine ⟨dotProduct q v₀, ⟨v₀, hv₀, rfl⟩, fun v hv ↦ hv₀.2 v hv, fun v hv ↦ ?_⟩
    exact ⟨fun hvΔ ↦ le_antisymm (hv₀.2 v hv) (hvΔ.2 v₀ hv₀.1),
      fun heq ↦ ⟨hv, fun w hw ↦ heq ▸ hv₀.2 w hw⟩⟩
  choose d hd_att hd_le hd_iff using hd_ex
  -- By convenience of p i, d i ≥ q j for all j ∈ J, and in particular d i ≥ q j₀ > 0!
  have hd_pos_and_ge : ∀ i : Fin m, 0 < d i ∧ ∀ j ∈ J, q j ≤ d i := by
    intro i
    have hconv_i := isConvenientPoly_iff_exists_axis_monomial.mp (hconv i)
    obtain ⟨k₀, hk₀_pos, hk₀_mem⟩ := hconv_i j₀
    have hsingle_j₀ : dotProduct q (MvPolynomial.exponentCast (Finsupp.single j₀ k₀)) =
        (k₀ : ℝ) * q j₀ := by
      rw [MvPolynomial.exponentCast_single]
      simp only [dotProduct]
      rw [Finset.sum_eq_single j₀]
      · simp [mul_comm]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    have hd_pos : 0 < d i := by
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_pos
      have hle_d := hd_le i _ (exponentCast_mem_newtonPolyhedronInf hk₀_mem)
      rw [hsingle_j₀] at hle_d
      have hprod : q j₀ ≤ (k₀ : ℝ) * q j₀ := le_mul_of_one_le_left hq_j₀_pos.le hk1
      linarith
    refine ⟨hd_pos, fun j hj ↦ ?_⟩
    by_cases hqj : 0 < q j
    · obtain ⟨k, hk_pos, hk_mem⟩ := hconv_i j
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hle_d := hd_le i _ (exponentCast_mem_newtonPolyhedronInf hk_mem)
      have hsingle_j : dotProduct q (MvPolynomial.exponentCast (Finsupp.single j k)) =
          (k : ℝ) * q j := by
        rw [MvPolynomial.exponentCast_single]
        simp only [dotProduct]
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro l _ hl; simp [Pi.single_eq_of_ne hl]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hsingle_j] at hle_d
      linarith [le_mul_of_one_le_left hqj.le hk1]
    · linarith
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦ (hd_pos_and_ge i).1
  -- Hence 0 ∉ Δ, so Δ ∈ systemNewtonBoundaryInf p.
  have h0_notMem_Δ : (0 : Fin n → ℝ) ∉ Δ := by
    intro h0
    obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := hd_att i0_m
    choose w_max hw_max_mem hw_max_eq using hd_att
    have hw_sum : (∑ i, w_max i) ∈ systemNewtonPolyhedronInf p :=
      ⟨w_max, fun i ↦ (hw_max_mem i).1, rfl⟩
    have hle0 : dotProduct q (∑ i, w_max i) ≤ dotProduct q 0 := h0.2 _ hw_sum
    rw [dotProduct_finset_sum_right, dotProduct_zero] at hle0
    have hsum_pos : 0 < ∑ i : Fin m, dotProduct q (w_max i) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) ⟨i0_m, Finset.mem_univ i0_m⟩
      rw [hw_max_eq i]
      exact hd_pos i
    linarith
  have hΔ_bdry : Δ ∈ systemNewtonBoundaryInf p := ⟨hΔ_face, h0_notMem_Δ⟩
  -- Any exponent κ ∈ (p i).support using a variable l ∉ J has dotProduct q κ < 0 < d i,
  -- so κ cannot belong to Δi i!
  have hsupp_in_J : ∀ (i : Fin m) (κ : Fin n →₀ ℕ),
      κ ∈ (p i).support → MvPolynomial.exponentCast κ ∈ Δi i → ∀ l : Fin n, l ∉ J → κ l = 0 := by
    intro i κ hκ_supp hκ_Δ l hl_notJ
    by_contra hκl_ne
    have hκl_ge1 : (1 : ℝ) ≤ (κ l : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hκl_ne
    have hdeg_le : (p i).totalDegree ≤ ∑ i' : Fin m, (p i').totalDegree :=
      Finset.single_le_sum (f := fun i' ↦ (p i').totalDegree)
        (fun i' _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hκ_sum_le : ∀ j : Fin n, (κ j : ℝ) ≤ Dmax := by
      intro j
      have hj_le : (κ j : ℝ) ≤ ((p i).totalDegree : ℝ) := by
        have h1 := MvPolynomial.sum_le_totalDegree_of_mem_newtonPolytope
          (MvPolynomial.exponentCast_mem_newtonPolytope hκ_supp)
        have h2 : (κ j : ℝ) ≤ ∑ j' : Fin n, (κ j' : ℝ) :=
          Finset.single_le_sum (fun j' _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
        exact h2.trans h1
      have hD_le : ((p i).totalDegree : ℝ) ≤ Dmax := by
        dsimp only [Dmax]
        have : ((p i).totalDegree : ℝ) ≤ ∑ i' : Fin m, ((p i').totalDegree : ℝ) := by
          exact_mod_cast hdeg_le
        linarith
      exact hj_le.trans hD_le
    have hdot_split : dotProduct q (MvPolynomial.exponentCast κ) =
        (∑ j ∈ J, q j * (κ j : ℝ)) + ∑ j ∈ Jᶜ, q j * (κ j : ℝ) := by
      simp only [dotProduct, MvPolynomial.exponentCast_apply]
      rw [← Finset.sum_add_sum_compl J]
    have hJ_bound : ∑ j ∈ J, q j * (κ j : ℝ) ≤ Dmax * Qsum := by
      have h1 : ∑ j ∈ J, q j * (κ j : ℝ) ≤ ∑ j ∈ J, |(α j : ℝ)| * Dmax := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hqj : q j ≤ |(α j : ℝ)| := by
          simp only [q, hj, ↓reduceIte]
          exact neg_le_abs _
        calc
          q j * (κ j : ℝ) ≤ |(α j : ℝ)| * (κ j : ℝ) :=
            mul_le_mul_of_nonneg_right hqj (Nat.cast_nonneg _)
          _ ≤ |(α j : ℝ)| * Dmax :=
            mul_le_mul_of_nonneg_left (hκ_sum_le j) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have hQ : (∑ j ∈ J, |(α j : ℝ)|) * Dmax ≤ Qsum * Dmax :=
        mul_le_mul_of_nonneg_right (by dsimp [Qsum]; linarith)
          (by dsimp [Dmax]; positivity)
      linarith
    have hJc_bound : ∑ j ∈ Jᶜ, q j * (κ j : ℝ) ≤ -M := by
      have hl_mem : l ∈ Jᶜ := Finset.mem_compl.mpr hl_notJ
      have hnonpos : ∀ j ∈ Jᶜ, q j * (κ j : ℝ) ≤ 0 := by
        intro j hjc
        have hj_not : j ∉ J := Finset.mem_compl.mp hjc
        have hM_pos : 0 < M := by dsimp [M, Dmax, Qsum]; positivity
        simp only [q, hj_not, ↓reduceIte]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      have hsplit := Finset.add_sum_erase Jᶜ (fun j ↦ q j * (κ j : ℝ)) hl_mem
      have herase_nonpos : ∑ j ∈ Jᶜ.erase l, q j * (κ j : ℝ) ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hnonpos j (Finset.mem_of_mem_erase hj)
      have hl_term : q l * (κ l : ℝ) ≤ -M := by
        have hM_pos : 0 < M := by dsimp [M, Dmax, Qsum]; positivity
        simp only [q, hl_notJ, ↓reduceIte]
        nlinarith
      linarith
    have hdot_neg : dotProduct q (MvPolynomial.exponentCast κ) < 0 := by
      dsimp only [M] at hJc_bound
      linarith [hdot_split, hJ_bound, hJc_bound]
    have hdot_eq_d : dotProduct q (MvPolynomial.exponentCast κ) = d i :=
      (hd_iff i _ (exponentCast_mem_newtonPolyhedronInf hκ_supp)).mp hκ_Δ
    linarith [hd_pos i]
  -- Monomial asymptotic lemma along u(r):
  have hmonom_tendsto : ∀ (i : Fin m) (κ : Fin n →₀ ℕ), κ ∈ (p i).support →
      Tendsto (fun r : ℝ ↦ r ^ (d i) * ∏ j : Fin n, (u j r) ^ (κ j)) (𝓝[>] 0)
        (𝓝 (if MvPolynomial.exponentCast κ ∈ Δi i then ∏ j : Fin n, (c j) ^ (κ j) else 0)) := by
    intro i κ hκ_supp
    by_cases h_off : ∃ l : Fin n, l ∉ J ∧ κ l ≠ 0
    · obtain ⟨l, hl_notJ, hκl_ne⟩ := h_off
      have hnot_Δ : MvPolynomial.exponentCast κ ∉ Δi i :=
        fun hΔκ ↦ hκl_ne (hsupp_in_J i κ hκ_supp hΔκ l hl_notJ)
      rw [ite_eq_right hnot_Δ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu_zero l hl_notJ] with r hrl
      have hrl0 : u l r = 0 := hrl
      have hprod0 : ∏ j : Fin n, (u j r) ^ (κ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hrl0, zero_pow hκl_ne])
      simp [hprod0]
    · push Not at h_off
      have hdot_eq : dotProduct q (MvPolynomial.exponentCast κ) =
          - ∑ j : Fin n, (κ j : ℝ) * (α j : ℝ) := by
        simp only [dotProduct, MvPolynomial.exponentCast_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ∈ J
        · simp [q, hj]; ring
        · simp [h_off j hj]
      have hquot : Tendsto (fun r : ℝ ↦
          (∏ j : Fin n, (u j r) ^ (κ j)) / r ^ (∑ j : Fin n, (κ j : ℝ) * (α j : ℝ)))
          (𝓝[>] 0) (𝓝 (∏ j : Fin n, (c j) ^ (κ j))) := by
        have hfactor : ∀ j : Fin n,
            Tendsto (fun r : ℝ ↦ (u j r) ^ (κ j) / r ^ ((κ j : ℝ) * (α j : ℝ)))
              (𝓝[>] 0) (𝓝 ((c j) ^ (κ j))) := by
          intro j
          by_cases hj : j ∈ J
          · have h1 := ((hα_in j hj).2).pow (κ j)
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
            rw [div_pow, ← Real.rpow_natCast (r ^ (α j : ℝ)), ← Real.rpow_mul hr0.le,
              mul_comm (α j : ℝ)]
          · rw [h_off j hj]
            simp
        have hprod_tend := tendsto_finsetProd Finset.univ fun j _ ↦ hfactor j
        refine hprod_tend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
        rw [Finset.prod_div_distrib, Real.rpow_sum_of_pos hr0]
      have hexp_nonneg : 0 ≤ (∑ j : Fin n, (κ j : ℝ) * (α j : ℝ)) + d i := by
        have hle := hd_le i _ (exponentCast_mem_newtonPolyhedronInf hκ_supp)
        linarith [hdot_eq]
      have ht := tendsto_rpow_mul_of_tendsto_div_rpow hquot hexp_nonneg
      have hcond_iff : ((∑ j : Fin n, (κ j : ℝ) * (α j : ℝ)) + d i = 0) ↔
          MvPolynomial.exponentCast κ ∈ Δi i := by
        rw [hd_iff i _ (exponentCast_mem_newtonPolyhedronInf hκ_supp), hdot_eq]
        constructor <;> intro h <;> linarith
      by_cases hmem : MvPolynomial.exponentCast κ ∈ Δi i
      · rw [ite_eq_left hmem]
        simpa [hcond_iff.mpr hmem] using ht
      · rw [ite_eq_right hmem]
        have hne0 : (∑ j : Fin n, (κ j : ℝ) * (α j : ℝ)) + d i ≠ 0 :=
          fun h0 ↦ hmem (hcond_iff.mp h0)
        simpa [hne0] using ht
  -- Step 4: Vanishing of p_{i, Δ_i}(c) for every i = 1, ..., m.
  let pΔ : Fin m → MvPolynomial (Fin n) ℝ := systemPrincipalPartInf p Δ hΔ_face
  have hpΔ_eq : ∀ i : Fin m, pΔ i = principalPartInf (p i) (Δi i) := fun i ↦ by
    simp [pΔ, hcomp_eq]
  have hpΔ_eval_c : ∀ i : Fin m, MvPolynomial.eval c (pΔ i) = 0 := by
    intro i
    have hlhs : Tendsto (fun r : ℝ ↦ r ^ (d i) * MvPolynomial.eval (fun j ↦ u j r) (p i))
        (𝓝[>] 0) (𝓝 (MvPolynomial.eval c (pΔ i))) := by
      rw [hpΔ_eq i, eval_principalPartInf]
      have hsum_tend := tendsto_finsetSum (p i).support fun κ hκ ↦
        (hmonom_tendsto i κ hκ).const_mul ((p i).coeff κ)
      have hlim_eq : (∑ κ ∈ (p i).support, (p i).coeff κ *
          if MvPolynomial.exponentCast κ ∈ Δi i then ∏ j : Fin n, c j ^ κ j else 0) =
          ∑ κ ∈ (p i).support,
            if MvPolynomial.exponentCast κ ∈ Δi i then
              (p i).coeff κ * ∏ j : Fin n, c j ^ κ j else 0 :=
        Finset.sum_congr rfl fun κ _ ↦ by split_ifs <;> ring
      rw [hlim_eq] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards with r
      rw [MvPolynomial.eval_eq', Finset.mul_sum]
      exact Finset.sum_congr rfl fun κ _ ↦ by ring
    have hrhs : Tendsto (fun r : ℝ ↦ r ^ (d i) * MvPolynomial.eval (fun j ↦ u j r) (p i))
        (𝓝[>] 0) (𝓝 0) := by
      have hF_lim : Tendsto (fun r : ℝ ↦ MvPolynomial.eval (fun j ↦ u j r) (p i))
          (𝓝[>] 0) (𝓝 (t i)) := by
        have hsub0 : Tendsto (fun r : ℝ ↦ MvPolynomial.eval (fun j ↦ u j r) (p i) - t i)
            (𝓝[>] 0) (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            (by simpa using tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
          filter_upwards [hF_ev i] with r hr
          simpa [Real.norm_eq_abs] using hr
        simpa using hsub0.add (tendsto_const_nhds (x := t i))
      simpa using (tendsto_rpow_pos (hd_pos i)).mul hF_lim
    exact tendsto_nhds_unique hlhs hrhs
  -- Toric partial derivative asymptotics along u(r) for j ∈ J and vanishing off J.
  have htoric_tendsto_J : ∀ (i : Fin m) (j : Fin n), j ∈ J →
      Tendsto (fun r : ℝ ↦ r ^ (d i) * (u j r *
        MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i))))
        (𝓝[>] 0) (𝓝 (c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i)))) := by
    intro i j _
    have htarget : c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i)) =
        ∑ κ ∈ (p i).support, (κ j : ℝ) * (p i).coeff κ *
          if MvPolynomial.exponentCast κ ∈ Δi i then ∏ l : Fin n, c l ^ κ l else 0 := by
      have heval_toric : c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i)) =
          MvPolynomial.eval c (MvPolynomial.X j * MvPolynomial.pderiv j (pΔ i)) := by
        simp
      rw [heval_toric, hpΔ_eq i, X_mul_pderiv_principalPartInf, eval_principalPartInf]
      have hsub_supp : (MvPolynomial.X j * MvPolynomial.pderiv j (p i)).support ⊆
          (p i).support := by
        intro κ hκ
        rw [MvPolynomial.mem_support_iff] at hκ ⊢
        rw [coeff_X_mul_pderiv] at hκ
        exact right_ne_zero_of_mul hκ
      rw [Finset.sum_subset hsub_supp]
      · refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [coeff_X_mul_pderiv]
        split_ifs <;> ring
      · intro κ _ hκ_not
        rw [MvPolynomial.notMem_support_iff.mp hκ_not]
        split_ifs <;> ring
    rw [htarget]
    have hsum_tend := tendsto_finsetSum (p i).support fun κ hκ ↦
      (hmonom_tendsto i κ hκ).const_mul ((κ j : ℝ) * (p i).coeff κ)
    refine hsum_tend.congr' ?_
    filter_upwards with r
    have heval_u : u j r * MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)) =
        MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.X j * MvPolynomial.pderiv j (p i)) := by
      simp
    rw [heval_u, MvPolynomial.eval_eq']
    have hsub_supp : (MvPolynomial.X j * MvPolynomial.pderiv j (p i)).support ⊆
        (p i).support := by
      intro κ hκ
      rw [MvPolynomial.mem_support_iff] at hκ ⊢
      rw [coeff_X_mul_pderiv] at hκ
      exact right_ne_zero_of_mul hκ
    rw [Finset.sum_subset hsub_supp]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [coeff_X_mul_pderiv]
      ring
    · intro κ _ hκ_not
      simp [MvPolynomial.notMem_support_iff.mp hκ_not]
  have hpderiv_zero_off_J : ∀ (i : Fin m) (j : Fin n), j ∉ J →
      MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i)) = 0 := by
    intro i j hj_notJ
    have hzero_poly : MvPolynomial.X j * MvPolynomial.pderiv j (pΔ i) = 0 := by
      ext κ
      rw [hpΔ_eq i, X_mul_pderiv_principalPartInf, coeff_principalPartInf, coeff_X_mul_pderiv]
      have h0coeff : (0 : MvPolynomial (Fin n) ℝ).coeff κ = 0 := by simp
      rw [h0coeff]
      split_ifs with hΔκ
      · by_cases hsupp : κ ∈ (p i).support
        · rw [hsupp_in_J i κ hsupp hΔκ j hj_notJ, Nat.cast_zero, zero_mul]
        · rw [MvPolynomial.notMem_support_iff.mp hsupp, mul_zero]
      · rfl
    have heval0 := congrArg (MvPolynomial.eval c) hzero_poly
    simp only [map_mul, MvPolynomial.eval_X, map_zero] at heval0
    exact (mul_eq_zero.mp heval0).resolve_left (hc_ne j)
  -- Step 5: Puiseux valuations of the multipliers μ_i(r) and dominant scaling rate γ < 0.
  let I0 : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ mu i =ᶠ[𝓝[>] 0] 0
  have hmu_zero : ∀ i : Fin m, i ∉ I0 → mu i =ᶠ[𝓝[>] 0] 0 := by
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hmu_exp : ∀ i : Fin m, ∃ (β : ℚ) (b : ℝ),
      (i ∈ I0 → b ≠ 0 ∧ Tendsto (fun r : ℝ ↦ mu i r / r ^ (β : ℝ)) (𝓝[>] 0) (𝓝 b) ∧
        0 ≤ β) ∧
      (i ∉ I0 → β = 0 ∧ b = 0) := by
    intro i
    by_cases hi : i ∈ I0
    · have hne : ¬ mu i =ᶠ[𝓝[>] 0] 0 := (Finset.mem_filter.mp hi).2
      obtain ⟨β, b, hb, htend⟩ := (hmu_puis i).tendsto_div_rpow hne
      have hbdd : ∀ᶠ r : ℝ in 𝓝[>] 0, |mu i r| ≤ 1 := by
        filter_upwards [hmu_S1_ev] with r hr
        have hle : |mu i r| ≤ ∑ l : Fin m, |mu l r| :=
          Finset.single_le_sum (f := fun l ↦ |mu l r|)
            (fun l _ ↦ abs_nonneg _) (Finset.mem_univ i)
        linarith
      have hβ_nn : 0 ≤ β := by
        exact_mod_cast nonneg_of_tendsto_div_rpow_of_bounded hb htend hbdd
      exact ⟨β, b, fun _ ↦ ⟨hb, htend, hβ_nn⟩, fun hnot ↦ absurd hi hnot⟩
    · exact ⟨0, 0, fun hmem ↦ absurd hmem hi, fun _ ↦ ⟨rfl, rfl⟩⟩
  choose β b hβ_in hβ_out using hmu_exp
  -- Because ∑ |mu_i(r)| = 1 near 0⁺, there exists i* ∈ I0 with β i* = 0!
  have hex_i_star : ∃ i_star ∈ I0, β i_star = 0 := by
    by_contra! hall_ne0
    have hlim0 : ∀ i : Fin m, Tendsto (fun r : ℝ ↦ |mu i r|) (𝓝[>] 0) (𝓝 0) := by
      intro i
      by_cases hi : i ∈ I0
      · have hβ_pos : (0 : ℝ) < (β i : ℝ) := by
          have hnn := (hβ_in i hi).2.2
          have hne := hall_ne0 i hi
          have hlt : 0 < β i := lt_of_le_of_ne hnn hne.symm
          exact_mod_cast hlt
        have ht : Tendsto (mu i) (𝓝[>] 0) (𝓝 0) := by
          have h1 := tendsto_rpow_mul_of_tendsto_div_rpow (γ := 0) (hβ_in i hi).2.1 (by linarith)
          have hne0 : (β i : ℝ) + 0 ≠ 0 := by linarith
          rw [ite_eq_right hne0] at h1
          simpa using h1
        simpa using ht.abs
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmu_zero i hi] with r hr
        simp [hr]
    have hsum0 : Tendsto (fun r : ℝ ↦ ∑ i : Fin m, |mu i r|) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hlim0 i)
    have hsum1 : Tendsto (fun r : ℝ ↦ ∑ i : Fin m, |mu i r|) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmu_S1_ev] with r hr
      exact hr.symm
    linarith [tendsto_nhds_unique hsum0 hsum1]
  obtain ⟨i_star, hi_star_I0, hβ_i_star⟩ := hex_i_star
  have hI0_ne : I0.Nonempty := ⟨i_star, hi_star_I0⟩
  let rate : Fin m → ℝ := fun i ↦ (β i : ℝ) - d i
  obtain ⟨i_min, hi_min_I0, hi_min_le⟩ := I0.exists_min_image rate hI0_ne
  let γ : ℝ := rate i_min
  have hγ_le_star : γ ≤ - d i_star := by
    have hle := hi_min_le i_star hi_star_I0
    dsimp only [γ, rate] at hle ⊢
    rw [hβ_i_star, Rat.cast_zero, zero_sub] at hle
    exact hle
  -- Define the nonzero left-kernel vector cbar : Fin m → ℝ.
  let cbar : Fin m → ℝ := fun i ↦ if i ∈ I0 ∧ rate i = γ then b i else 0
  have hcbar_ne : cbar ≠ 0 := by
    intro h0
    have h_at_min : cbar i_min = 0 := congrFun h0 i_min
    have hcond : i_min ∈ I0 ∧ rate i_min = γ := ⟨hi_min_I0, rfl⟩
    simp only [cbar, hcond, and_self, ↓reduceIte] at h_at_min
    exact (hβ_in i_min hi_min_I0).1 h_at_min
  -- Show cbar is in the left kernel of toricJacobianMatrix pΔ c!
  have hcbar_ker : ∀ j : Fin n,
      ∑ i : Fin m, cbar i * (c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i))) = 0 := by
    intro j
    by_cases hj : j ∈ J
    · -- Compare two limits of r^(-γ) * u_j(r) * ∑_i mu_i(r) ∂_j p_i(u(r)) as r → 0⁺!
      have hexp_uj : 0 ≤ (α j : ℝ) + (-γ) := by
        have hqj_le : q j ≤ d i_star := (hd_pos_and_ge i_star).2 j hj
        have hqj_eq : q j = -(α j : ℝ) := by simp [q, hj]
        linarith [hγ_le_star, hqj_le, hqj_eq]
      have huj_scaled : Tendsto (fun r : ℝ ↦ r ^ (-γ) * u j r) (𝓝[>] 0)
          (𝓝 (if (α j : ℝ) + (-γ) = 0 then c j else 0)) :=
        tendsto_rpow_mul_of_tendsto_div_rpow (hα_in j hj).2 hexp_uj
      have hG_lim0 : Tendsto (fun r : ℝ ↦
          ∑ i : Fin m, mu i r * MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))
          (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
        filter_upwards [hG_ev j] with r hr
        simpa [Real.norm_eq_abs] using hr
      have htotal_zero : Tendsto (fun r : ℝ ↦
          (r ^ (-γ) * u j r) *
            ∑ i : Fin m, mu i r * MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using huj_scaled.mul hG_lim0
      -- Now compute the limit term-by-term over i ∈ Fin m!
      have hterm_lim : ∀ i : Fin m, Tendsto (fun r : ℝ ↦
          r ^ (-γ) * (mu i r * (u j r *
            MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))))
          (𝓝[>] 0)
          (𝓝 (cbar i * (c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i))))) := by
        intro i
        by_cases hi : i ∈ I0
        · have hrate_ge : 0 ≤ rate i - γ := sub_nonneg.mpr (hi_min_le i hi)
          have hmu_scaled : Tendsto (fun r : ℝ ↦ r ^ (-γ - d i) * mu i r) (𝓝[>] 0)
              (𝓝 (if (β i : ℝ) + (-γ - d i) = 0 then b i else 0)) :=
            tendsto_rpow_mul_of_tendsto_div_rpow (hβ_in i hi).2.1
              (by dsimp [rate] at hrate_ge; linarith)
          have hprod_i := hmu_scaled.mul (htoric_tendsto_J i j hj)
          have hcbar_i : (if (β i : ℝ) + (-γ - d i) = 0 then b i else 0) = cbar i := by
            have hiff : ((β i : ℝ) + (-γ - d i) = 0) ↔ rate i = γ := by
              dsimp [rate]; constructor <;> intro h <;> linarith
            simp [cbar, hi, hiff]
          rw [hcbar_i] at hprod_i
          refine hprod_i.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
          have hrpow : r ^ (-γ - d i) * r ^ (d i) = r ^ (-γ) := by
            rw [← Real.rpow_add hr0, sub_add_cancel]
          calc
            (r ^ (-γ - d i) * mu i r) * (r ^ (d i) * (u j r *
                MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i))))
                = (r ^ (-γ - d i) * r ^ (d i)) * (mu i r * (u j r *
                    MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))) := by ring
            _ = r ^ (-γ) * (mu i r * (u j r *
                  MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))) := by
                rw [hrpow]
        · have hcbar0 : cbar i = 0 := by simp [cbar, hi]
          rw [hcbar0, zero_mul]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hmu_zero i hi] with r hr
          simp [hr]
      have hsum_lim := tendsto_finsetSum Finset.univ (fun i _ ↦ hterm_lim i)
      have htotal_eq : Tendsto (fun r : ℝ ↦
          (r ^ (-γ) * u j r) *
            ∑ i : Fin m, mu i r * MvPolynomial.eval (fun l ↦ u l r) (MvPolynomial.pderiv j (p i)))
          (𝓝[>] 0)
          (𝓝 (∑ i : Fin m, cbar i *
            (c j * MvPolynomial.eval c (MvPolynomial.pderiv j (pΔ i))))) := by
        refine hsum_lim.congr' ?_
        filter_upwards with r
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact tendsto_nhds_unique htotal_eq htotal_zero
    · -- For j ∉ J, ∂_j (pΔ i)(c) = 0 for every i!
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hpderiv_zero_off_J i j hj, mul_zero, mul_zero]
  -- Contradict Khovanskii non-degeneracy at Δ and torus point c!
  have hrank : (toricJacobianMatrix pΔ c).rank = m :=
    hkhov Δ hΔ_bdry c hc_ne hpΔ_eval_c
  have hcbar_eq_zero : cbar = 0 :=
    (toricJacobianMatrix_rank_eq_iff_forall_comb_eq_zero pΔ c).mp hrank cbar hcbar_ker
  exact hcbar_ne hcbar_eq_zero

/-! ### Non-Vacuity Witness -/

private lemma convex_dotProduct_le_const {n : ℕ} (q : Fin n → ℝ) (B : ℝ) :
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

/-- Joint satisfiability witness in dimension `(n, m) = (2, 2)`: the polynomial map
`F(x_0, x_1) = (x_0^2 + x_1^2 + 1, x_0^2 + 2 x_1^2)` is both convenient and Khovanskii
non-degenerate at infinity, so `\widetilde{K}_\infty(F) = \emptyset`. -/
theorem exists_convenient_khovanskiiNondegenerateInf_quadratic :
    ∃ p : Fin 2 → MvPolynomial (Fin 2) ℝ,
      IsConvenientSystem p ∧ IsKhovanskiiNondegenerateInf p ∧
        (let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
          fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x.ofLp (p i)
        ¬ ∃ (t : EuclideanSpace ℝ (Fin 2)) (x : ℕ → EuclideanSpace ℝ (Fin 2)),
          Tendsto (fun k ↦ ‖x k‖) atTop atTop ∧
          Tendsto (fun k ↦ F (x k)) atTop (𝓝 t) ∧
          Tendsto (fun k ↦ sInf ((fun lam : Fin 2 → ℝ ↦
            ‖∑ i : Fin 2, lam i • gradient (fun y ↦ F y i) (x k)‖) ''
              {lam : Fin 2 → ℝ | ∑ i : Fin 2, |lam i| = 1})) atTop (𝓝 0)) := by
  classical
  let p0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1
  let p1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.C 2 * MvPolynomial.X 1 ^ 2
  let p : Fin 2 → MvPolynomial (Fin 2) ℝ := ![p0, p1]
  let u0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let u1 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  have h01 : u0 ≠ u1 := fun h ↦ by simpa [u0, u1] using DFunLike.congr_fun h 0
  have h00 : u0 ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  have h10 : u1 ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  have hp0_coeff0 : p0.coeff u0 = 1 := by
    simp only [p0, u0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one, ite_true]
    rw [ite_eq_right h01.symm, ite_eq_right h00.symm]
    ring
  have hp0_coeff1 : p0.coeff u1 = 1 := by
    simp only [p0, u1, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one, ite_true]
    rw [ite_eq_right h01, ite_eq_right h10.symm]
    ring
  have hp0_coeffz : p0.coeff 0 = 1 := by
    simp only [p0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one, ite_true]
    rw [ite_eq_right h00, ite_eq_right h10]
    ring
  have hp1_coeff0 : p1.coeff u0 = 1 := by
    simp only [p1, u0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C_mul, ite_true]
    rw [ite_eq_right h01.symm]
    ring
  have hp1_coeff1 : p1.coeff u1 = 2 := by
    simp only [p1, u1, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C_mul, ite_true]
    rw [ite_eq_right h01]
    ring
  have hp0_supp0 : u0 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff0])
  have hp0_supp1 : u1 ∈ p0.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp0_coeff1])
  have hp1_supp0 : u0 ∈ p1.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp1_coeff0])
  have hp1_supp1 : u1 ∈ p1.support := MvPolynomial.mem_support_iff.mpr (by norm_num [hp1_coeff1])
  have hconv : IsConvenientSystem p := by
    rw [isConvenientSystem_iff_exists_axis_monomial]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by decide, hp0_supp0⟩
    · exact ⟨2, by decide, hp0_supp1⟩
    · exact ⟨2, by decide, hp1_supp0⟩
    · exact ⟨2, by decide, hp1_supp1⟩
  have hp0_supp_sub : p0.support ⊆ {u0, u1, 0} := fun u hu ↦ by
    by_cases hw0 : u = u0
    · simp [hw0]
    · by_cases hw1 : u = u1
      · simp [hw1]
      · by_cases hwz : u = 0
        · simp [hwz]
        · exfalso
          apply MvPolynomial.mem_support_iff.mp hu
          simp only [p0, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
            MvPolynomial.coeff_X_pow, MvPolynomial.coeff_one]
          rw [ite_eq_right (Ne.symm hw0), ite_eq_right (Ne.symm hw1), ite_eq_right (Ne.symm hwz)]
          ring
  have hkhov : IsKhovanskiiNondegenerateInf p := by
    intro Δ hΔ x hx hzero
    obtain ⟨q, hΔq, -⟩ := hΔ.1.exists_weight_eq_sSup
    have hcomp_eq : systemFaceComponent p Δ hΔ.1 =
        fun i ↦ exposedMaxFace (newtonPolyhedronInf (p i)) q := by
      have hsub := systemFaceComponent_exposedMaxFace p q
      convert hsub using 2
    have hpos_q : 0 < q 0 ∨ 0 < q 1 := by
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
    let jstar : Fin 2 := if q 0 ≥ q 1 then 0 else 1
    let ustar : Fin 2 →₀ ℕ := Finsupp.single jstar 2
    have hqj_pos : 0 < q jstar := by
      dsimp only [jstar]
      split_ifs with h01'
      · exact hpos_q.elim id (fun h1 ↦ by linarith)
      · exact hpos_q.elim (fun h0 ↦ by linarith) id
    have hdot_u0 : dotProduct q (MvPolynomial.exponentCast u0) = 2 * q 0 := by
      simp [u0, dotProduct, Fin.sum_univ_two]; ring
    have hdot_u1 : dotProduct q (MvPolynomial.exponentCast u1) = 2 * q 1 := by
      simp [u1, dotProduct, Fin.sum_univ_two]; ring
    have hdot_ustar : dotProduct q (MvPolynomial.exponentCast ustar) = 2 * q jstar := by
      dsimp only [ustar, jstar]
      split_ifs
      · simpa [u0] using hdot_u0
      · simpa [u1] using hdot_u1
    have hjstar_supp : ustar ∈ p0.support := by
      dsimp only [ustar, jstar]
      split_ifs
      · exact hp0_supp0
      · exact hp0_supp1
    have hjstar_coeff : p0.coeff ustar = 1 := by
      dsimp only [ustar, jstar]
      split_ifs
      · exact hp0_coeff0
      · exact hp0_coeff1
    have hjstar_mem : MvPolynomial.exponentCast ustar ∈ systemFaceComponent p Δ hΔ.1 0 := by
      rw [hcomp_eq]
      refine ⟨exponentCast_mem_newtonPolyhedronInf hjstar_supp, fun v hv ↦ ?_⟩
      rw [hdot_ustar]
      refine convexHull_min ?_ (convex_dotProduct_le_const q (2 * q jstar)) hv
      rintro w (⟨u, hu, rfl⟩ | rfl)
      · have hle_star : ∀ j : Fin 2, 2 * q j ≤ 2 * q jstar := fun j ↦ by
          dsimp only [jstar]
          split_ifs with h01'
          · fin_cases j <;> simp [h01']
          · fin_cases j
            · simp; linarith
            · simp
        rcases Finset.mem_insert.mp (hp0_supp_sub hu) with rfl | hu'
        · exact show dotProduct q (MvPolynomial.exponentCast u0) ≤ 2 * q jstar from
            hdot_u0 ▸ hle_star 0
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact show dotProduct q (MvPolynomial.exponentCast u1) ≤ 2 * q jstar from
              hdot_u1 ▸ hle_star 1
          · rw [Finset.mem_singleton.mp hu'', MvPolynomial.exponentCast_zero]
            change dotProduct q 0 ≤ 2 * q jstar
            rw [dotProduct_zero]; linarith
      · change dotProduct q 0 ≤ 2 * q jstar
        rw [dotProduct_zero]; linarith
    have heval_pos : 0 < MvPolynomial.eval x (systemPrincipalPartInf p Δ hΔ.1 0) := by
      classical
      rw [systemPrincipalPartInf_apply, eval_principalPartInf]
      have hterm_nn : ∀ u ∈ (p 0).support,
          0 ≤ (if MvPolynomial.exponentCast u ∈ systemFaceComponent p Δ hΔ.1 0 then
            (p 0).coeff u * ∏ j : Fin 2, x j ^ u j else 0) := by
        intro u hu
        split_ifs
        · refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ ↦ ?_)
          · change 0 ≤ p0.coeff u
            rcases Finset.mem_insert.mp (hp0_supp_sub hu) with rfl | hu'
            · linarith [hp0_coeff0]
            · rcases Finset.mem_insert.mp hu' with rfl | hu''
              · linarith [hp0_coeff1]
              · rw [Finset.mem_singleton.mp hu'']; linarith [hp0_coeffz]
          · have hu_even : Even (u j) := by
              rcases Finset.mem_insert.mp (hp0_supp_sub hu) with rfl | hu'
              · fin_cases j <;> simp [u0]
              · rcases Finset.mem_insert.mp hu' with rfl | hu''
                · fin_cases j <;> simp [u1]
                · rw [Finset.mem_singleton.mp hu'']; simp
            exact hu_even.pow_nonneg (x j)
        · exact le_rfl
      have hmem_supp : ustar ∈ (p 0).support := hjstar_supp
      have hterm_pos : 0 < (if MvPolynomial.exponentCast ustar ∈
          systemFaceComponent p Δ hΔ.1 0 then
          (p 0).coeff ustar * ∏ j : Fin 2, x j ^ ustar j else 0) := by
        rw [ite_eq_left hjstar_mem]
        have hcoeff1 : (p 0).coeff ustar = 1 := hjstar_coeff
        have hprod_pos : 0 < ∏ j : Fin 2, x j ^ ustar j :=
          Finset.prod_pos fun j _ ↦ by
            dsimp only [ustar]
            by_cases hj : j = jstar
            · rw [hj, Finsupp.single_eq_same]
              exact sq_pos_of_ne_zero (hx jstar)
            · rw [Finsupp.single_eq_of_ne hj, pow_zero]
              exact zero_lt_one
        linarith [hcoeff1 ▸ one_mul (∏ j : Fin 2, x j ^ ustar j) ▸ hprod_pos]
      exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn hmem_supp)
    exact absurd (hzero 0) heval_pos.ne'
  exact ⟨p, hconv, hkhov,
    not_exists_palaisSmale_seq_of_convenient_khovanskii (by decide) hconv hkhov⟩

end Papers.arxiv_1611_07108
