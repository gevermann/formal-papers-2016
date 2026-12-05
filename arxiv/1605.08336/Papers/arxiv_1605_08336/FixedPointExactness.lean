module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirsad Cosovic, Dejan Vukobratovic,
   "Distributed Gauss-Newton Method for AC State Estimation: A Belief Propagation Approach",
   arXiv:1605.08336 (v1), https://arxiv.org/abs/1605.08336. Original paper copyright (c) 2016
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1605_08336.InfoBeliefPropagation

/-!
# Universal Fixed-Point Exactness of Gaussian Belief Propagation

This module proves that on an arbitrary (possibly loopy) linear-Gaussian factor graph with nonzero
edge Jacobian entries, any fixed point of canonical or variance-form Gaussian belief propagation
with positive marginal precisions solves the exact Gauss-Newton weighted normal equations
(Eq. (4.1)) and globally minimizes the weighted least-squares objective (Eq. (5)):

* `infoBpFixedPoint_solves_normalEq`, `infoBpFixedPoint_isMinOn_wls`: handles uninformative
  (`prec = 0`, `ξ → ∞`) edges as well as positive-precision edges.
* `bpFixedPoint_solves_normalEq`, `bpFixedPoint_isMinOn_wls`: variance-form corollaries for
  strictly positive message variances.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

public section

namespace Papers.arxiv_1605_08336

open scoped BigOperators
open Matrix

private theorem info_var_edge_split {V F : Type*} [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    {msg : InfoBPMessages V F}
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    {m : V} {s : F} (hadj : FG.adj m s) :
    (infoMarginal FG msg.factorToVar m).prec =
        (msg.factorToVar s m).prec + (msg.varToFactor m s).prec ∧
      (infoMarginal FG msg.factorToVar m).info =
        (msg.factorToVar s m).info + (msg.varToFactor m s).info := by
  have hs_mem : s ∈ FG.varNeighbors m := (FG.mem_varNeighbors).mpr hadj
  have hprec : (msg.varToFactor m s).prec =
      ∑ c ∈ (FG.varNeighbors m).erase s, (msg.factorToVar c m).prec := by
    rw [hfix_v2f m s hadj, infoVarToFactorUpdate_prec]
  have hinfo : (msg.varToFactor m s).info =
      ∑ c ∈ (FG.varNeighbors m).erase s, (msg.factorToVar c m).info := by
    rw [hfix_v2f m s hadj, infoVarToFactorUpdate_info]
  refine ⟨?_, ?_⟩
  · rw [infoMarginal_prec, hprec, ← Finset.add_sum_erase (FG.varNeighbors m) _ hs_mem]
  · rw [infoMarginal_info, hinfo, ← Finset.add_sum_erase (FG.varNeighbors m) _ hs_mem]

private theorem info_at_most_one_zero_prec {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {msg : InfoBPMessages V F}
    (hmar : ∀ m : V, 0 < (infoMarginal FG msg.factorToVar m).prec)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = infoFactorToVarUpdate FG msg.varToFactor a m)
    {s : F} {m₁ m₂ : V} (hm₁ : m₁ ∈ FG.factorNeighbors s) (hm₂ : m₂ ∈ FG.factorNeighbors s)
    (hne : m₁ ≠ m₂) (hzero : (msg.varToFactor m₁ s).prec = 0) :
    0 < (msg.varToFactor m₂ s).prec := by
  have hadj₁ : FG.adj m₁ s := (FG.mem_factorNeighbors).mp hm₁
  have hadj₂ : FG.adj m₂ s := (FG.mem_factorNeighbors).mp hm₂
  have hm₁_er : m₁ ∈ (FG.factorNeighbors s).erase m₂ := Finset.mem_erase.mpr ⟨hne, hm₁⟩
  have hf2v_uninf : msg.factorToVar s m₂ = InfoGaussianMsg.uninformative := by
    rw [hfix_f2v s m₂ hadj₂]
    refine infoFactorToVarUpdate_eq_uninformative FG msg.varToFactor s m₂ ?_
    intro ⟨_, hall⟩
    have hlt := hall m₁ hm₁_er (hJ m₁ s hadj₁)
    linarith
  have hsplit := (info_var_edge_split FG hfix_v2f hadj₂).1
  rw [hf2v_uninf, InfoGaussianMsg.uninformative_prec, zero_add] at hsplit
  rw [← hsplit]
  exact hmar m₂

private theorem info_factor_proportionality_of_all_pos {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {msg : InfoBPMessages V F}
    (hmar : ∀ m : V, 0 < (infoMarginal FG msg.factorToVar m).prec)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = infoFactorToVarUpdate FG msg.varToFactor a m)
    (s : F) (hall : ∀ b ∈ FG.factorNeighbors s, 0 < (msg.varToFactor b s).prec)
    {m : V} (hm : m ∈ FG.factorNeighbors s) :
    (msg.factorToVar s m).prec * infoMarginalMean FG msg m - (msg.factorToVar s m).info =
      -(FG.J s m * (FG.v s)⁻¹ * (FG.r s - FG.J.mulVec (infoMarginalMean FG msg) s)) := by
  set N := FG.factorNeighbors s
  set xHat := infoMarginalMean FG msg
  set res := FG.r s - FG.J.mulVec xHat s
  set α := -res / FG.v s
  have hv_pos : 0 < FG.v s := FG.hv s
  have hv_ne : FG.v s ≠ 0 := ne_of_gt hv_pos
  have hf2v_eq : ∀ k ∈ N, 0 < (msg.factorToVar s k).prec ∧
      (msg.factorToVar s k).prec⁻¹ = (FG.J s k ^ 2)⁻¹ *
        (FG.v s + ∑ b ∈ N.erase k, FG.J s b ^ 2 * (msg.varToFactor b s).prec⁻¹) ∧
      (msg.factorToVar s k).mean = (FG.J s k)⁻¹ *
        (FG.r s - ∑ b ∈ N.erase k, FG.J s b * (msg.varToFactor b s).mean) := by
    intro k hk
    have hadj : FG.adj k s := (FG.mem_factorNeighbors).mp hk
    have hJk : FG.J s k ≠ 0 := hJ k s hadj
    have hpos_er : ∀ b ∈ N.erase k, FG.J s b ≠ 0 → 0 < (msg.varToFactor b s).prec :=
      fun b hb _ ↦ hall b (Finset.mem_of_mem_erase hb)
    have hupd := hfix_f2v s k hadj
    rw [infoFactorToVarUpdate_eq_of_pos FG msg.varToFactor s k hJk hpos_er] at hupd
    have hvarOut := infoFactorToVarUpdate_varOut_pos FG hJk hpos_er
    refine ⟨?_, ?_, ?_⟩
    · rw [hupd]; exact inv_pos.mpr hvarOut
    · rw [hupd]; dsimp only [N]; simp only [inv_inv]
    · rw [hupd, InfoGaussianMsg.mean_def]
      dsimp only [N]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hvarOut)]
      simp_rw [← InfoGaussianMsg.mean_def]
  have hvar_bal : ∀ k ∈ N,
      (msg.factorToVar s k).prec⁻¹ * FG.J s k ^ 2 -
        ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * FG.J s b ^ 2 = FG.v s := by
    intro k hk
    have hadj : FG.adj k s := (FG.mem_factorNeighbors).mp hk
    have hJk_sq : FG.J s k ^ 2 ≠ 0 := pow_ne_zero 2 (hJ k s hadj)
    rw [(hf2v_eq k hk).2.1]
    have hcancel :
        (FG.J s k ^ 2)⁻¹ *
            (FG.v s + ∑ b ∈ N.erase k, FG.J s b ^ 2 * (msg.varToFactor b s).prec⁻¹) *
            FG.J s k ^ 2 =
          FG.v s + ∑ b ∈ N.erase k, FG.J s b ^ 2 * (msg.varToFactor b s).prec⁻¹ := by
      rw [mul_right_comm, inv_mul_cancel₀ hJk_sq, one_mul]
    rw [hcancel]
    have hcomm : ∑ b ∈ N.erase k, FG.J s b ^ 2 * (msg.varToFactor b s).prec⁻¹ =
        ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * FG.J s b ^ 2 :=
      Finset.sum_congr rfl (fun b _ ↦ mul_comm _ _)
    linarith [hcomm]
  have hv2f_sub : ∀ b ∈ N,
      (msg.varToFactor b s).mean - xHat b =
        (msg.varToFactor b s).prec⁻¹ *
          ((msg.factorToVar s b).prec * xHat b - (msg.factorToVar s b).info) := by
    intro b hb
    have hadj : FG.adj b s := (FG.mem_factorNeighbors).mp hb
    have hsplit := info_var_edge_split FG hfix_v2f hadj
    have hmar_info : (infoMarginal FG msg.factorToVar b).info =
        (infoMarginal FG msg.factorToVar b).prec * xHat b := by
      dsimp only [xHat]
      rw [infoMarginalMean_apply, mul_div_cancel₀ _ (ne_of_gt (hmar b))]
    rw [hsplit.1, hsplit.2, add_mul] at hmar_info
    have hbal : (msg.varToFactor b s).prec * xHat b - (msg.varToFactor b s).info =
        -((msg.factorToVar s b).prec * xHat b - (msg.factorToVar s b).info) := by
      linarith [hmar_info]
    have hb_ne : (msg.varToFactor b s).prec ≠ 0 := ne_of_gt (hall b hb)
    rw [InfoGaussianMsg.mean_def]
    field_simp [hb_ne]
    linarith [hbal]
  have hmean_bal : ∀ k ∈ N,
      (msg.factorToVar s k).prec⁻¹ *
          (FG.J s k * ((msg.factorToVar s k).prec * xHat k - (msg.factorToVar s k).info)) -
        ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ *
          (FG.J s b * ((msg.factorToVar s b).prec * xHat b - (msg.factorToVar s b).info)) =
        -res := by
    intro k hk
    have hadj : FG.adj k s := (FG.mem_factorNeighbors).mp hk
    have hJk : FG.J s k ≠ 0 := hJ k s hadj
    have hfk_pos : (msg.factorToVar s k).prec ≠ 0 := ne_of_gt (hf2v_eq k hk).1
    have hhead :
        (msg.factorToVar s k).prec⁻¹ *
            (FG.J s k * ((msg.factorToVar s k).prec * xHat k - (msg.factorToVar s k).info)) =
          FG.J s k * xHat k - FG.J s k * (msg.factorToVar s k).mean := by
      rw [InfoGaussianMsg.mean_def]
      field_simp [hfk_pos]
    have hr_eq : FG.J s k * (msg.factorToVar s k).mean =
        FG.r s - ∑ b ∈ N.erase k, FG.J s b * (msg.varToFactor b s).mean := by
      rw [(hf2v_eq k hk).2.2, mul_inv_cancel_left₀ hJk]
    have htail :
        (∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ *
            (FG.J s b * ((msg.factorToVar s b).prec * xHat b - (msg.factorToVar s b).info))) =
          ∑ b ∈ N.erase k, FG.J s b * ((msg.varToFactor b s).mean - xHat b) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hv2f_sub b (Finset.mem_of_mem_erase hb)]
      ring
    have hmulVec : FG.J.mulVec xHat s = ∑ b ∈ N, FG.J s b * xHat b := by
      simp only [Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
      have hnot : ¬ FG.adj b s := fun h ↦ hb ((FG.mem_factorNeighbors).mpr h)
      rw [FG.J_support b s hnot, zero_mul]
    have hsplit_x :
        FG.J s k * xHat k + ∑ b ∈ N.erase k, FG.J s b * xHat b = FG.J.mulVec xHat s := by
      rw [hmulVec, Finset.add_sum_erase N (fun b ↦ FG.J s b * xHat b) hk]
    have hsub_sum :
        (∑ b ∈ N.erase k, FG.J s b * ((msg.varToFactor b s).mean - xHat b)) =
          (∑ b ∈ N.erase k, FG.J s b * (msg.varToFactor b s).mean) -
            ∑ b ∈ N.erase k, FG.J s b * xHat b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    dsimp only [res]
    linarith [hhead, hr_eq, htail, hsplit_x, hsub_sum]
  set w : V → ℝ := fun k ↦ FG.J s k ^ 2
  set β : V → ℝ := fun k ↦
    FG.J s k * ((msg.factorToVar s k).prec * xHat k - (msg.factorToVar s k).info)
  set d : V → ℝ := fun k ↦ (msg.factorToVar s k).prec⁻¹ + (msg.varToFactor k s).prec⁻¹
  set u : V → ℝ := fun k ↦ β k - α * w k
  have hd_pos : ∀ k ∈ N, 0 < d k := fun k hk ↦
    add_pos (inv_pos.mpr (hf2v_eq k hk).1) (inv_pos.mpr (hall k hk))
  have hu_eq : ∀ k ∈ N,
      (msg.factorToVar s k).prec⁻¹ * u k -
        ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * u b = 0 := by
    intro k hk
    have hV := hvar_bal k hk
    have hM := hmean_bal k hk
    have hlin :
        (msg.factorToVar s k).prec⁻¹ * (β k - α * w k) -
          ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * (β b - α * w b) =
        ((msg.factorToVar s k).prec⁻¹ * β k -
            ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * β b) -
          α * ((msg.factorToVar s k).prec⁻¹ * w k -
            ∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * w b) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      have hterm :
          (∑ b ∈ N.erase k, (msg.varToFactor b s).prec⁻¹ * (α * w b)) =
            ∑ b ∈ N.erase k, α * ((msg.varToFactor b s).prec⁻¹ * w b) :=
        Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hterm]
      ring
    rw [show u = fun b ↦ β b - α * w b from rfl, hlin, hM, hV]
    simp only [α]
    field_simp [hv_ne]
    ring
  set C : ℝ := ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ * u b
  have hu_val : ∀ k ∈ N, u k = C / d k := by
    intro k hk
    have h1 := hu_eq k hk
    have hsplit := Finset.add_sum_erase N (fun b ↦ (msg.varToFactor b s).prec⁻¹ * u b) hk
    have hmul : d k * u k = C := by dsimp only [d, C]; linarith [h1, hsplit]
    rw [eq_div_iff (ne_of_gt (hd_pos k hk)), mul_comm]
    exact hmul
  set K : ℝ := FG.v s + ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ * w b
  have hK_pos : 0 < K := by
    refine add_pos_of_pos_of_nonneg hv_pos (Finset.sum_nonneg fun b hb ↦ ?_)
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hall b hb))) (sq_nonneg _)
  have hw_val : ∀ k ∈ N, w k = K / d k := by
    intro k hk
    have hV := hvar_bal k hk
    have hsplit := Finset.add_sum_erase N (fun b ↦ (msg.varToFactor b s).prec⁻¹ * w b) hk
    have hmul : d k * w k = K := by dsimp only [d, K]; linarith [hV, hsplit]
    rw [eq_div_iff (ne_of_gt (hd_pos k hk)), mul_comm]
    exact hmul
  have hratio_lt : ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ / d b < 1 := by
    have hsum_w : ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ * w b =
        K * ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ / d b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hw_val b hb]; ring
    have hlt : ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ * w b < K := by dsimp only [K]; linarith
    rw [hsum_w] at hlt
    exact (mul_lt_iff_lt_one_right hK_pos).mp hlt
  have hC_eq : C = C * ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ / d b := by
    calc
      C = ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ * (C / d b) :=
        Finset.sum_congr rfl fun b hb ↦ by rw [hu_val b hb]
      _ = C * ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ / d b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hC_zero : C = 0 := by
    by_contra hC_ne
    have hone : ∑ b ∈ N, (msg.varToFactor b s).prec⁻¹ / d b = 1 :=
      mul_left_cancel₀ hC_ne (by linarith [hC_eq])
    linarith [hratio_lt]
  have hum : u m = 0 := by rw [hu_val m hm, hC_zero, zero_div]
  have hβm : β m = α * w m := sub_eq_zero.mp hum
  have hadj : FG.adj m s := (FG.mem_factorNeighbors).mp hm
  have hJm_ne : FG.J s m ≠ 0 := hJ m s hadj
  have h1 : FG.J s m * ((msg.factorToVar s m).prec * xHat m - (msg.factorToVar s m).info) =
      FG.J s m * (α * FG.J s m) := by
    calc
      FG.J s m * ((msg.factorToVar s m).prec * xHat m - (msg.factorToVar s m).info)
        = β m := by dsimp only [β]
      _ = α * w m := hβm
      _ = FG.J s m * (α * FG.J s m) := by dsimp only [w]; ring
  have hres := mul_left_cancel₀ hJm_ne h1
  rw [hres]
  simp only [α, res]
  ring

private theorem info_factor_proportionality {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {msg : InfoBPMessages V F} (hvalid : msg.IsValid FG)
    (hmar : ∀ m : V, 0 < (infoMarginal FG msg.factorToVar m).prec)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = infoFactorToVarUpdate FG msg.varToFactor a m)
    (s : F) {m : V} (hadj : FG.adj m s) :
    (msg.factorToVar s m).prec * infoMarginalMean FG msg m - (msg.factorToVar s m).info =
      -(FG.J s m * (FG.v s)⁻¹ * (FG.r s - FG.J.mulVec (infoMarginalMean FG msg) s)) := by
  rw [InfoBPMessages.isValid_def] at hvalid
  set N := FG.factorNeighbors s
  set xHat := infoMarginalMean FG msg
  have hm : m ∈ N := (FG.mem_factorNeighbors).mpr hadj
  by_cases hzero : ∃ m₀ ∈ N, (msg.varToFactor m₀ s).prec = 0
  · obtain ⟨m₀, hm₀, hm₀_zero⟩ := hzero
    have hadj₀ : FG.adj m₀ s := (FG.mem_factorNeighbors).mp hm₀
    have hm₀_info : (msg.varToFactor m₀ s).info = 0 :=
      InfoGaussianMsg.IsValid.info_eq_zero (hvalid m₀ s hadj₀).1 hm₀_zero
    have hall_er : ∀ b ∈ N.erase m₀, 0 < (msg.varToFactor b s).prec := fun b hb ↦
      info_at_most_one_zero_prec FG hJ hmar hfix_v2f hfix_f2v
        hm₀ (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm hm₀_zero
    have hsplit₀ := info_var_edge_split FG hfix_v2f hadj₀
    have hf2v₀_prec : (msg.factorToVar s m₀).prec = (infoMarginal FG msg.factorToVar m₀).prec := by
      linarith [hsplit₀.1, hm₀_zero]
    have hf2v₀_info : (msg.factorToVar s m₀).info = (infoMarginal FG msg.factorToVar m₀).info := by
      linarith [hsplit₀.2, hm₀_info]
    have hmar₀_pos : 0 < (infoMarginal FG msg.factorToVar m₀).prec := hmar m₀
    have hf2v₀_mean : (msg.factorToVar s m₀).mean = xHat m₀ := by
      dsimp only [xHat]
      rw [InfoGaussianMsg.mean_def, infoMarginalMean_apply, hf2v₀_info, hf2v₀_prec]
    have hupd₀ := hfix_f2v s m₀ hadj₀
    rw [infoFactorToVarUpdate_eq_of_pos FG msg.varToFactor s m₀ (hJ m₀ s hadj₀)
      (fun b hb _ ↦ hall_er b hb)] at hupd₀
    have hvarOut₀ := infoFactorToVarUpdate_varOut_pos FG (hJ m₀ s hadj₀)
      (fun b hb _ ↦ hall_er b hb)
    have hf2v₀_upd_mean : (msg.factorToVar s m₀).mean =
        (FG.J s m₀)⁻¹ *
          (FG.r s - ∑ b ∈ N.erase m₀, FG.J s b * (msg.varToFactor b s).mean) := by
      rw [hupd₀, InfoGaussianMsg.mean_def]
      dsimp only [N]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ (ne_of_gt hvarOut₀)]
      simp_rw [← InfoGaussianMsg.mean_def]
    have hv2f_mean_eq : ∀ b ∈ N.erase m₀, (msg.varToFactor b s).mean = xHat b := by
      intro b hb
      have hadjb : FG.adj b s := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
      have hm₀_er : m₀ ∈ N.erase b :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hb).symm, hm₀⟩
      have hf2vb : msg.factorToVar s b = InfoGaussianMsg.uninformative := by
        rw [hfix_f2v s b hadjb]
        refine infoFactorToVarUpdate_eq_uninformative FG msg.varToFactor s b ?_
        intro ⟨_, hallb⟩
        have hlt := hallb m₀ hm₀_er (hJ m₀ s hadj₀)
        linarith [hm₀_zero]
      have hsplitb := info_var_edge_split FG hfix_v2f hadjb
      rw [hf2vb, InfoGaussianMsg.uninformative_prec, InfoGaussianMsg.uninformative_info,
        zero_add, zero_add] at hsplitb
      dsimp only [xHat]
      rw [InfoGaussianMsg.mean_def, infoMarginalMean_apply, ← hsplitb.1, ← hsplitb.2]
    have hr₀ : FG.J s m₀ * xHat m₀ = FG.r s - ∑ b ∈ N.erase m₀, FG.J s b * xHat b := by
      have h1 : FG.J s m₀ * (msg.factorToVar s m₀).mean =
          FG.r s - ∑ b ∈ N.erase m₀, FG.J s b * (msg.varToFactor b s).mean := by
        rw [hf2v₀_upd_mean, mul_inv_cancel_left₀ (hJ m₀ s hadj₀)]
      rw [hf2v₀_mean] at h1
      rw [h1]
      congr 1
      exact Finset.sum_congr rfl fun b hb ↦ by rw [hv2f_mean_eq b hb]
    have hmulVec : FG.J.mulVec xHat s = ∑ b ∈ N, FG.J s b * xHat b := by
      simp only [Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
      have hnot : ¬ FG.adj b s := fun h ↦ hb ((FG.mem_factorNeighbors).mpr h)
      rw [FG.J_support b s hnot, zero_mul]
    have hres_zero : FG.r s - FG.J.mulVec xHat s = 0 := by
      rw [hmulVec, ← Finset.add_sum_erase N (fun b ↦ FG.J s b * xHat b) hm₀]
      linarith [hr₀]
    rw [hres_zero, mul_zero, neg_zero]
    by_cases hmm₀ : m = m₀
    · subst hmm₀
      have hmar_info : (infoMarginal FG msg.factorToVar m).info =
          (infoMarginal FG msg.factorToVar m).prec * xHat m := by
        dsimp only [xHat]
        rw [infoMarginalMean_apply, mul_div_cancel₀ _ (ne_of_gt hmar₀_pos)]
      rw [← hf2v₀_info, ← hf2v₀_prec] at hmar_info
      linarith [hmar_info]
    · have hm₀_er : m₀ ∈ N.erase m := Finset.mem_erase.mpr ⟨Ne.symm hmm₀, hm₀⟩
      have hf2vm : msg.factorToVar s m = InfoGaussianMsg.uninformative := by
        rw [hfix_f2v s m hadj]
        refine infoFactorToVarUpdate_eq_uninformative FG msg.varToFactor s m ?_
        intro ⟨_, hallm⟩
        have hlt := hallm m₀ hm₀_er (hJ m₀ s hadj₀)
        linarith [hm₀_zero]
      simp [hf2vm]
  · push Not at hzero
    have hall : ∀ b ∈ N, 0 < (msg.varToFactor b s).prec := fun b hb ↦ by
      have hadjb : FG.adj b s := (FG.mem_factorNeighbors).mp hb
      exact lt_of_le_of_ne (InfoGaussianMsg.IsValid.nonneg (hvalid b s hadjb).1)
        (Ne.symm (hzero b hb))
    exact info_factor_proportionality_of_all_pos FG hJ hmar hfix_v2f hfix_f2v s hall hm

/-- **Universal Canonical Fixed-Point Exactness Theorem**: on any (possibly loopy)
linear-Gaussian factor graph with nonzero edge Jacobian entries, any valid fixed point of the
canonical information-form BP equations whose variable marginals all have positive precision
solves the weighted normal equations (Eq. (4.1)). -/
theorem infoBpFixedPoint_solves_normalEq {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {msg : InfoBPMessages V F}
    (hvalid : msg.IsValid FG)
    (hmar : ∀ m : V, 0 < (infoMarginal FG msg.factorToVar m).prec)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = infoFactorToVarUpdate FG msg.varToFactor a m) :
    SatisfiesNormalEq FG.J FG.v FG.r (infoMarginalMean FG msg) := by
  rw [satisfiesNormalEq_iff_componentwise]
  intro m
  set xHat := infoMarginalMean FG msg
  have hsum_zero :
      ∑ s ∈ FG.varNeighbors m,
        ((msg.factorToVar s m).prec * xHat m - (msg.factorToVar s m).info) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← infoMarginal_prec, ← infoMarginal_info]
    dsimp only [xHat]
    rw [infoMarginalMean_apply, mul_div_cancel₀ _ (ne_of_gt (hmar m)), sub_self]
  have hprop_sum :
      ∑ s ∈ FG.varNeighbors m,
        ((msg.factorToVar s m).prec * xHat m - (msg.factorToVar s m).info) =
      -(∑ s ∈ FG.varNeighbors m, FG.J s m * (FG.v s)⁻¹ * (FG.r s - FG.J.mulVec xHat s)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    exact info_factor_proportionality FG hJ hvalid hmar hfix_v2f hfix_f2v s
      ((FG.mem_varNeighbors).mp hs)
  have hfull_sum :
      ∑ s ∈ FG.varNeighbors m, FG.J s m * (FG.v s)⁻¹ * (FG.r s - FG.J.mulVec xHat s) =
        ∑ s : F, FG.J s m * (FG.v s)⁻¹ * (FG.r s - FG.J.mulVec xHat s) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_
    have hnot : ¬ FG.adj m s := fun h ↦ hs ((FG.mem_varNeighbors).mpr h)
    rw [FG.J_support m s hnot, zero_mul, zero_mul]
  linarith [hsum_zero, hprop_sum, hfull_sum]

/-- Any valid fixed point satisfying the hypotheses of `infoBpFixedPoint_solves_normalEq`
globally minimizes the linearized WLS objective (Eq. (5)). -/
theorem infoBpFixedPoint_isMinOn_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    {msg : InfoBPMessages V F}
    (hvalid : msg.IsValid FG)
    (hmar : ∀ m : V, 0 < (infoMarginal FG msg.factorToVar m).prec)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = infoVarToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = infoFactorToVarUpdate FG msg.varToFactor a m) :
    IsMinOn (wlsObjective FG.r FG.v FG.J) Set.univ (infoMarginalMean FG msg) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq FG.hv FG.J _).mpr
    (infoBpFixedPoint_solves_normalEq FG hJ hvalid hmar hfix_v2f hfix_f2v)

/-- **Universal Variance-Form Fixed-Point Exactness Theorem**: any positive-variance fixed point
of the variance-form Gaussian BP equations on a (possibly loopy) linear-Gaussian factor graph
solves the Gauss-Newton weighted normal equations (Eq. (4.1)). -/
theorem bpFixedPoint_solves_normalEq {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg : ∀ m : V, (FG.varNeighbors m).Nonempty)
    {msg : GaussianBPMessages V F}
    (hpos : msg.IsPositiveVar FG)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = varToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = factorToVarUpdate FG msg.varToFactor a m) :
    SatisfiesNormalEq FG.J FG.v FG.r (bpMarginalMean FG msg) := by
  rw [GaussianBPMessages.isPositiveVar_def] at hpos
  let imsg : InfoBPMessages V F := msg.toInfo
  have hvalid : imsg.IsValid FG := by
    rw [InfoBPMessages.isValid_def]
    intro m a hadj
    simp only [imsg, GaussianBPMessages.toInfo_varToFactor, GaussianBPMessages.toInfo_factorToVar]
    exact ⟨InfoGaussianMsg.ofGaussianMsg_isValid (le_of_lt (hpos m a hadj).1),
      InfoGaussianMsg.ofGaussianMsg_isValid (le_of_lt (hpos m a hadj).2)⟩
  have hmar : ∀ m : V, 0 < (infoMarginal FG imsg.factorToVar m).prec := by
    intro m
    rw [infoMarginal_prec]
    refine Finset.sum_pos (fun c hc ↦ ?_) (hdeg m)
    simp only [imsg, GaussianBPMessages.toInfo_factorToVar, InfoGaussianMsg.ofGaussianMsg_prec]
    exact inv_pos.mpr (hpos m c ((FG.mem_varNeighbors).mp hc)).2
  have hfix_v2f' : ∀ m a, FG.adj m a →
      imsg.varToFactor m a = infoVarToFactorUpdate FG imsg.factorToVar m a := by
    intro m a hadj
    have hvar_pos : 0 < (msg.varToFactor m a).var := (hpos m a hadj).1
    have hvar_eq := congrArg GaussianMsg.var (hfix_v2f m a hadj)
    have hmean_eq := congrArg GaussianMsg.mean (hfix_v2f m a hadj)
    rw [varToFactorUpdate_var, aggVariance_def] at hvar_eq
    rw [varToFactorUpdate_mean, aggMean_def, aggVariance_def] at hmean_eq
    have hinv_eq : ((msg.varToFactor m a).var)⁻¹ =
        ∑ c ∈ (FG.varNeighbors m).erase a, ((msg.factorToVar c m).var)⁻¹ := by
      rw [hvar_eq, inv_inv]
    ext
    · simpa [imsg] using hinv_eq
    · simp only [imsg, GaussianBPMessages.toInfo_varToFactor, InfoGaussianMsg.ofGaussianMsg_info,
        infoVarToFactorUpdate_info, GaussianBPMessages.toInfo_factorToVar]
      rw [hmean_eq, div_eq_mul_inv, mul_assoc, ← hvar_eq, mul_inv_cancel₀ (ne_of_gt hvar_pos),
        mul_one]
  have hfix_f2v' : ∀ a m, FG.adj m a →
      imsg.factorToVar a m = infoFactorToVarUpdate FG imsg.varToFactor a m := by
    intro a m hadj
    have hJa : FG.J a m ≠ 0 := hJ m a hadj
    have hpos_er : ∀ b ∈ (FG.factorNeighbors a).erase m,
        FG.J a b ≠ 0 → 0 < (imsg.varToFactor b a).prec := by
      intro b hb _
      have hadjb : FG.adj b a := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
      simp only [imsg, GaussianBPMessages.toInfo_varToFactor, InfoGaussianMsg.ofGaussianMsg_prec]
      exact inv_pos.mpr (hpos b a hadjb).1
    rw [infoFactorToVarUpdate_eq_of_pos FG imsg.varToFactor a m hJa hpos_er]
    have hvar_eq := congrArg GaussianMsg.var (hfix_f2v a m hadj)
    have hmean_eq := congrArg GaussianMsg.mean (hfix_f2v a m hadj)
    rw [factorToVarUpdate_var, factorToVarVariance_def] at hvar_eq
    rw [factorToVarUpdate_mean, factorToVarMean_def] at hmean_eq
    have hsum_var :
        (∑ b ∈ (FG.factorNeighbors a).erase m, FG.J a b ^ 2 * (imsg.varToFactor b a).prec⁻¹) =
          ∑ b ∈ (FG.factorNeighbors a).erase m, FG.J a b ^ 2 * (msg.varToFactor b a).var := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [imsg]
    have hsum_mean :
        (∑ b ∈ (FG.factorNeighbors a).erase m,
            FG.J a b * ((imsg.varToFactor b a).info / (imsg.varToFactor b a).prec)) =
          ∑ b ∈ (FG.factorNeighbors a).erase m, FG.J a b * (msg.varToFactor b a).mean := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hadjb : FG.adj b a := (FG.mem_factorNeighbors).mp (Finset.mem_of_mem_erase hb)
      have hvb : (msg.varToFactor b a).var ≠ 0 := ne_of_gt (hpos b a hadjb).1
      simp only [imsg, GaussianBPMessages.toInfo_varToFactor, InfoGaussianMsg.ofGaussianMsg_info,
        InfoGaussianMsg.ofGaussianMsg_prec]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ hvb]
    ext
    · simp only [imsg, GaussianBPMessages.toInfo_factorToVar, InfoGaussianMsg.ofGaussianMsg_prec]
      rw [hsum_var, ← hvar_eq]
    · simp only [imsg, GaussianBPMessages.toInfo_factorToVar, InfoGaussianMsg.ofGaussianMsg_info]
      rw [hsum_var, hsum_mean, ← hvar_eq, ← hmean_eq]
  have hmean_eq : infoMarginalMean FG imsg = bpMarginalMean FG msg := by
    ext m
    simp only [infoMarginalMean_apply, infoMarginal_info, infoMarginal_prec, imsg,
      GaussianBPMessages.toInfo_factorToVar, InfoGaussianMsg.ofGaussianMsg_info,
      InfoGaussianMsg.ofGaussianMsg_prec, bpMarginalMean_apply, marginalInference_mean,
      aggMean_def, aggVariance_def]
    rw [div_eq_mul_inv]
  rw [← hmean_eq]
  exact infoBpFixedPoint_solves_normalEq FG hJ hvalid hmar hfix_v2f' hfix_f2v'

/-- Any positive-variance fixed point of variance-form Gaussian BP globally minimizes the
linearized WLS objective over `Set.univ`. -/
theorem bpFixedPoint_isMinOn_wls {V F : Type*}
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
    (FG : LinearGaussianFactorGraph V F) [DecidableRel FG.adj]
    (hJ : ∀ m a, FG.adj m a → FG.J a m ≠ 0)
    (hdeg : ∀ m : V, (FG.varNeighbors m).Nonempty)
    {msg : GaussianBPMessages V F}
    (hpos : msg.IsPositiveVar FG)
    (hfix_v2f : ∀ m a, FG.adj m a →
      msg.varToFactor m a = varToFactorUpdate FG msg.factorToVar m a)
    (hfix_f2v : ∀ a m, FG.adj m a →
      msg.factorToVar a m = factorToVarUpdate FG msg.varToFactor a m) :
    IsMinOn (wlsObjective FG.r FG.v FG.J) Set.univ (bpMarginalMean FG msg) :=
  (isMinOn_univ_wlsObjective_iff_satisfiesNormalEq FG.hv FG.J _).mpr
    (bpFixedPoint_solves_normalEq FG hJ hdeg hpos hfix_v2f hfix_f2v)

end Papers.arxiv_1605_08336
