module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun and Lizhi Cheng,
   "A note on alternating minimization algorithms: Bregman frame", arXiv:1605.08290v1
   (Bregman_frames_for_alternating_minimization_algorithm.tex, 2016-05-25),
   https://arxiv.org/abs/1605.08290. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_1605_08290.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hybrid `PLAM-AM` Scheme and Group-Sparse Example (Eq. (2))

Formalizes the hybrid `PLAM-AM` instantiation of the Bregman frame and the motivating group-sparse
inverse problem Eq. (2) from Section 1 of `arXiv:1605.08290v1` (lines 58–67, 134):
$$\min_{y \in \mathbb{R}^{N_1},\; z \in \mathbb{R}^{N_2}}
  \lambda_1 \|y\|_1 + \|A y - z\|_2^2 + \lambda_2 \|z\|_{1,2},$$
where $\mathbb{R}^{N_2} = \bigoplus_{g=1}^M \mathbb{R}^{d_g}$ carries the group $\ell_{2,1}$
regularizer `Optimization.weightedGroupL21`:

- **Hybrid `PLAM-AM` frame (`IsPLAMAMSeq`, `isBregmanAMSeq_plamam_iff_isPLAMAMSeq`)**: exact
  equivalence with Algorithm 1 (`IsBregmanAMSeq`) via the PLAM kernel
  $\phi^k(u) = \frac{\alpha_k}{2}\|u\|^2 - H(u, z^k)$ and $\psi^k \equiv 0$.
- **Problem Eq. (2) regularity and closed-form updates**: continuity, coercivity,
  $C^\infty$ smoothness and adjoint gradient of $H(y, z) = \|A y - z\|_2^2$, closed-form
  coordinatewise/block soft-thresholding updates (`isPLAMAMSeq_problem2_iff_eq_softThreshold`),
  and constructive iterate existence (`exists_isPLAMAMSeq_problem2`).
- **Semialgebraic KL property and finite-length convergence**: semialgebraicity of `problem2Obj`
  yielding `VariationalAnalysis.IsSubdiffKLFun` (`isSubdiffKLFun_problem2Obj`), and global
  finite-length convergence to a limiting critical point (`plamam_problem2_kl_tendsto`) via
  `TauCeti.summable_norm_sub_and_tendsto_of_kl_descent` using the $2$-strong convexity of
  $z \mapsto \|A y - z\|_2^2$ (note $\psi^k \equiv 0$ has modulus $0$).

## Main declarations

- `Papers.arxiv_1605_08290.IsPLAMAMSeq`,
  `Papers.arxiv_1605_08290.isBregmanAMSeq_plamam_iff_isPLAMAMSeq`.
- `Papers.arxiv_1605_08290.problem2H`, `Papers.arxiv_1605_08290.problem2Obj`,
  `Papers.arxiv_1605_08290.coercive_problem2Obj`,
  `Papers.arxiv_1605_08290.hasFDerivAt_problem2H`.
- `Papers.arxiv_1605_08290.proximal_lin_sq_eq`,
  `Papers.arxiv_1605_08290.isPLAMAMSeq_problem2_iff_eq_softThreshold`,
  `Papers.arxiv_1605_08290.exists_isPLAMAMSeq_problem2`.
- `Papers.arxiv_1605_08290.isSemialgebraicEReal_of_isDefinableFun`,
  `Papers.arxiv_1605_08290.isDefinableFun_linearMap_apply`,
  `Papers.arxiv_1605_08290.isDefinableFun_finset_sum`,
  `Papers.arxiv_1605_08290.isSubdiffKLFun_problem2Obj`,
  `Papers.arxiv_1605_08290.plamam_problem2_kl_tendsto`.

## Source correspondence

- `Bregman_frames_for_alternating_minimization_algorithm.tex` (`arXiv:1605.08290v1`, Sections 1–2):
  - Problem Eq. (2) and hybrid `PLAM-AM` strategy (lines 58–67, 134): `IsPLAMAMSeq`,
    `isBregmanAMSeq_plamam_iff_isPLAMAMSeq`, `problem2H`, `problem2Obj`,
    `isPLAMAMSeq_problem2_iff_eq_softThreshold`, `exists_isPLAMAMSeq_problem2`,
    `isSubdiffKLFun_problem2Obj`, `plamam_problem2_kl_tendsto`.

## Formalization notes

None for Eq. (2) itself; note that in Eq. (2) (lines 58–66), the paper illustrates combining a PLAM
update on the first block with an exact AM update on the second block (matching `IsPLAMAMSeq`), and
then states the symmetric `AM-PLAM` scheme with AM on $y$ and PLAM on $z$ (formalized as
`IsAMPLAMSeq` in `BregmanFrame.lean`). Because $\psi^k \equiv 0$ in `PLAM-AM` violates the
$\nu_{\psi^k} > 0$ condition of Proposition 5, `plamam_problem2_kl_tendsto` derives sufficient
decrease directly from the $2$-strong convexity of $z \mapsto \|A y - z\|_2^2$.
-/

@[expose] public section

namespace Papers.arxiv_1605_08290

open Filter Set Optimization
open scoped InnerProductSpace Topology

/-! ### Hybrid `PLAM-AM` Scheme and Bregman Reduction -/

section HybridPLAMAM

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]

/-- Hybrid `PLAM-AM` sequence: linearized proximal update on the first block `y` and exact
minimization on the second block `z`. -/
def IsPLAMAMSeq (H : E₁ × E₂ → ℝ) (g₁ : E₁ × E₂ → E₁) (f : E₁ → EReal) (g : E₂ → EReal)
    (α : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) : Prop :=
  ∀ k : ℕ,
    IsMinOn (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
      Set.univ (y (k + 1)) ∧
    IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1))

/-- Definitional unfolding of `IsPLAMAMSeq`. -/
theorem isPLAMAMSeq_def (H : E₁ × E₂ → ℝ) (g₁ : E₁ × E₂ → E₁) (f : E₁ → EReal) (g : E₂ → EReal)
    (α : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂) :
    IsPLAMAMSeq H g₁ f g α y z =
      ∀ k : ℕ,
        IsMinOn
          (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1)) := rfl

/-- Simplification equivalence for `IsPLAMAMSeq`. -/
@[simp, grind =]
theorem isPLAMAMSeq_iff {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁} {f : E₁ → EReal} {g : E₂ → EReal}
    {α : ℕ → ℝ} {y : ℕ → E₁} {z : ℕ → E₂} :
    IsPLAMAMSeq H g₁ f g α y z ↔
      ∀ k : ℕ,
        IsMinOn
          (fun u ↦ ((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u)
          Set.univ (y (k + 1)) ∧
        IsMinOn (fun v ↦ (H (y (k + 1), v) : EReal) + g v) Set.univ (z (k + 1)) := Iff.rfl

private lemma isMinOn_add_const_iff' {α : Type*} (φ : α → EReal) (c : ℝ) (s : Set α) (x : α) :
    IsMinOn (fun u ↦ φ u + (c : EReal)) s x ↔ IsMinOn φ s x := by
  refine forall₂_congr fun u _ ↦ ?_
  constructor
  · intro h
    change φ x + (c : EReal) ≤ φ u + (c : EReal) at h
    have h' := add_le_add h (le_refl ((-c : ℝ) : EReal))
    simp only [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h'
    exact h'
  · intro h
    exact add_le_add h (le_refl (c : EReal))

private lemma plam_bregman_obj_eq' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {gh : E → E} (hh : ∀ u, HasFDerivAt h (innerSL ℝ (gh u)) u) (α : ℝ) (y u : E) :
    h u + bregmanDivergence (fun w ↦ α / 2 * ‖w‖ ^ 2 - h w) u y =
      h y + (⟪gh y, u - y⟫_ℝ + α / 2 * ‖u - y‖ ^ 2) := by
  have hq : HasFDerivAt (fun w : E ↦ α / 2 * ‖w‖ ^ 2) (innerSL ℝ (α • y)) y := by
    have h1 := (hasFDerivAt_half_norm_sq y).const_smul α
    convert h1 using 1
    · ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp [innerSL_apply_apply]
  have hk : HasFDerivAt (fun w ↦ α / 2 * ‖w‖ ^ 2 - h w)
      (innerSL ℝ (α • y) - innerSL ℝ (gh y)) y := hq.sub (hh y)
  rw [hk.bregmanDivergence_eq u, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
    real_inner_smul_left, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm u y]
  ring

/-- Hybrid `PLAM-AM` reduction: setting $\phi^k(y) = \frac{\alpha_k}{2}\|y\|^2 - H(y, z^k)$
and $\psi^k \equiv 0$ in `IsBregmanAMSeq` recovers `IsPLAMAMSeq`. -/
theorem isBregmanAMSeq_plamam_iff_isPLAMAMSeq {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] {H : E₁ × E₂ → ℝ} {g₁ : E₁ × E₂ → E₁}
    (f : E₁ → EReal) (g : E₂ → EReal) (α : ℕ → ℝ) (y : ℕ → E₁) (z : ℕ → E₂)
    (hH₁ : ∀ w u, HasFDerivAt (fun x ↦ H (x, w)) (innerSL ℝ (g₁ (u, w))) u) :
    IsBregmanAMSeq H f g (fun k u ↦ α k / 2 * ‖u‖ ^ 2 - H (u, z k)) (fun _ _ ↦ 0) y z ↔
      IsPLAMAMSeq H g₁ f g α y z := by
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · have hobj : (fun u ↦ (H (u, z k) : EReal) + f u +
        (bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : EReal)) =
        fun u ↦ (((⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) + f u) +
          (H (y k, z k) : EReal) := by
      ext u
      have heq := plam_bregman_obj_eq' (hH₁ (z k)) (α k) (y k) u
      calc (H (u, z k) : EReal) + f u +
            (bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : EReal)
          = f u + ((H (u, z k) +
              bregmanDivergence (fun w ↦ α k / 2 * ‖w‖ ^ 2 - H (w, z k)) u (y k) : ℝ) : EReal) :=
            by rw [EReal.coe_add]; ac_rfl
        _ = f u + ((H (y k, z k) +
              (⟪g₁ (y k, z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2) : ℝ) : EReal) := by
              rw [heq]
        _ = _ := by rw [EReal.coe_add]; ac_rfl
    rw [hobj, isMinOn_add_const_iff']
  · have hb0 : ∀ v₁ v₂ : E₂, bregmanDivergence (fun _ : E₂ ↦ (0 : ℝ)) v₁ v₂ = 0 := fun _ _ ↦ by
      rw [bregmanDivergence_def]; simp
    simp only [hb0, EReal.coe_zero, add_zero]

end HybridPLAMAM

/-! ### Group-Sparse Hybrid Model (Eq. (2)) -/

section Problem2Model

variable {N₁ M : ℕ} {d : Fin M → ℕ}

/-- Smooth quadratic coupling term $H(y, z) = \|A y - z\|_2^2$ for the group-sparse model. -/
noncomputable def problem2H
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (p : EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) : ℝ :=
  ‖A p.1 - p.2‖ ^ 2

/-- Definitional unfolding of `problem2H`. -/
theorem problem2H_def
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (p : EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    problem2H A p = ‖A p.1 - p.2‖ ^ 2 := rfl

/-- Evaluation formula for `problem2H`. -/
@[simp, grind =]
theorem problem2H_apply
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (y : EuclideanSpace ℝ (Fin N₁))
    (z : PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    problem2H A (y, z) = ‖A y - z‖ ^ 2 := rfl

/-- Group-sparse composite objective
$\Phi(y, z) = \lambda_1 \|y\|_1 + \|A y - z\|_2^2 + \lambda_2 \|z\|_{1,2}$
on `WithLp 2 (EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g ↦ EuclideanSpace ℝ (Fin (d g))))`. -/
noncomputable def problem2Obj
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) →
      EReal :=
  twoBlockCompositeObj
    (fun y ↦ (Optimization.weightedL1 lam₁ y : EReal))
    (problem2H A)
    (fun z ↦ (Optimization.weightedGroupL21 lam₂ z : EReal))

/-- Definitional unfolding of `problem2Obj`. -/
theorem problem2Obj_def
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))) :
    problem2Obj A lam₁ lam₂ p =
      twoBlockCompositeObj (fun y ↦ (Optimization.weightedL1 lam₁ y : EReal)) (problem2H A)
        (fun z ↦ (Optimization.weightedGroupL21 lam₂ z : EReal)) p := rfl

/-- Evaluation formula for `problem2Obj`. -/
@[simp, grind =]
theorem problem2Obj_apply
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ) (y : EuclideanSpace ℝ (Fin N₁))
    (z : PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    problem2Obj A lam₁ lam₂ (WithLp.toLp 2 (y, z)) =
      ((Optimization.weightedL1 lam₁ y + ‖A y - z‖ ^ 2 +
        Optimization.weightedGroupL21 lam₂ z : ℝ) : EReal) := by
  simp [problem2Obj_def, twoBlockCompositeObj_apply, problem2H_apply, EReal.coe_add]

theorem problem2Obj_ne_bot
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))) :
    problem2Obj A lam₁ lam₂ p ≠ ⊥ := by
  have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
  rw [hp, problem2Obj_apply]
  exact EReal.coe_ne_bot _

theorem problem2Obj_ne_top
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))) :
    problem2Obj A lam₁ lam₂ p ≠ ⊤ := by
  have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
  rw [hp, problem2Obj_apply]
  exact EReal.coe_ne_top _

/-- Continuity of `(problem2Obj A lam₁ lam₂).toReal`. -/
theorem continuous_problem2Obj_toReal
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ) :
    Continuous (fun p ↦ (problem2Obj A lam₁ lam₂ p).toReal) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N₁))
    (PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
  have heq : (fun p ↦ (problem2Obj A lam₁ lam₂ p).toReal) =
      fun p ↦ Optimization.weightedL1 lam₁ p.fst + ‖A p.fst - p.snd‖ ^ 2 +
        Optimization.weightedGroupL21 lam₂ p.snd := by
    ext p
    have hp : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
    conv_lhs => rw [hp, problem2Obj_apply, EReal.toReal_coe]
  rw [heq]
  have hf1 : Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) ↦ p.fst) :=
    continuous_fst.comp e.continuous
  have hf2 : Continuous (fun p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) ↦ p.snd) :=
    continuous_snd.comp e.continuous
  exact ((Optimization.continuous_weightedL1 lam₁).comp hf1).add
    ((((A.continuous.comp hf1).sub hf2).norm).pow 2) |>.add
    ((Optimization.continuous_weightedGroupL21 lam₂).comp hf2)

/-- Continuity of `problem2H A`. -/
theorem continuous_problem2H
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    Continuous (problem2H A) :=
  ((((A.continuous.comp continuous_fst).sub continuous_snd).norm).pow 2)

/-- Coercivity of `problem2Obj A lam₁ lam₂`: for `0 < lam₁` and `0 < lam₂`, every sublevel set
`{p | problem2Obj A lam₁ lam₂ p ≤ (C : EReal)}` is norm-bounded. -/
theorem coercive_problem2Obj
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (C : ℝ)
    {p : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))}
    (hp : problem2Obj A lam₁ lam₂ p ≤ (C : EReal)) :
    ‖p‖ ≤ Real.sqrt ((max C 0 / lam₁) ^ 2 + (max C 0 / lam₂) ^ 2) := by
  have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
  rw [hp_eq, problem2Obj_apply, EReal.coe_le_coe_iff] at hp
  have hw1 : 0 ≤ Optimization.weightedL1 lam₁ p.fst :=
    Optimization.weightedL1_nonneg hlam₁.le p.fst
  have hw2 : 0 ≤ Optimization.weightedGroupL21 lam₂ p.snd :=
    Optimization.weightedGroupL21_nonneg hlam₂.le p.snd
  have hsq_nonneg : 0 ≤ ‖A p.fst - p.snd‖ ^ 2 := sq_nonneg _
  have hl1_le : lam₁ * ∑ i : Fin N₁, |p.fst i| ≤ max C 0 := by
    rw [← Optimization.weightedL1_def]
    linarith [le_max_left C 0]
  have hl21_le : lam₂ * ∑ g : Fin M, ‖p.snd g‖ ≤ max C 0 := by
    rw [← Optimization.weightedGroupL21_def]
    linarith [le_max_left C 0]
  have hy_norm : ‖p.fst‖ ≤ max C 0 / lam₁ := by
    have hsum_le : ∑ i : Fin N₁, |p.fst i| ≤ max C 0 / lam₁ :=
      (le_div_iff₀ hlam₁).2 (by linarith)
    have hsq_le : ‖p.fst‖ ^ 2 ≤ (∑ i : Fin N₁, |p.fst i|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin N₁, p.fst i ^ 2
          = ∑ i : Fin N₁, |p.fst i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ (∑ i : Fin N₁, |p.fst i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    have h1 : ‖p.fst‖ ≤ ∑ i : Fin N₁, |p.fst i| :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).1 hsq_le
    exact h1.trans hsum_le
  have hz_norm : ‖p.snd‖ ≤ max C 0 / lam₂ := by
    have hsum_le : ∑ g : Fin M, ‖p.snd g‖ ≤ max C 0 / lam₂ :=
      (le_div_iff₀ hlam₂).2 (by linarith)
    have hsq_le : ‖p.snd‖ ^ 2 ≤ (∑ g : Fin M, ‖p.snd g‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun g _ ↦ norm_nonneg _
    have h1 : ‖p.snd‖ ≤ ∑ g : Fin M, ‖p.snd g‖ :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).1 hsq_le
    exact h1.trans hsum_le
  have hsq_p : ‖p‖ ^ 2 ≤ (max C 0 / lam₁) ^ 2 + (max C 0 / lam₂) ^ 2 := by
    conv_lhs => rw [hp_eq, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
      (pow_le_pow_left₀ (norm_nonneg _) hz_norm 2)
  exact (Real.le_sqrt_of_sq_le hsq_p)

/-- Infinite smoothness of `problem2H A`. -/
theorem contDiff_problem2H
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    ContDiff ℝ ⊤ (problem2H A) := by
  let L : (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) →L[ℝ]
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))) :=
    A.comp (.fst ℝ _ _) - .snd ℝ _ _
  have heq : problem2H A = fun p ↦ ⟪L p, L p⟫_ℝ := by
    ext p
    rw [problem2H_def, real_inner_self_eq_norm_sq]
    rfl
  rw [heq]
  exact L.contDiff.inner ℝ L.contDiff

/-- Exact Fréchet derivative and block partial gradients of `problem2H A`:
`∇_y H(y, z) = 2 A*(A y - z)` and `∇_z H(y, z) = 2 (z - A y)`. -/
theorem hasFDerivAt_problem2H
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (p : EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    HasFDerivAt (problem2H A)
      ((innerSL ℝ ((2 : ℝ) • A.adjoint (A p.1 - p.2))).comp (.fst ℝ _ _) +
        (innerSL ℝ ((2 : ℝ) • (p.2 - A p.1))).comp (.snd ℝ _ _)) p := by
  let L : (EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) →L[ℝ]
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))) :=
    A.comp (.fst ℝ _ _) - .snd ℝ _ _
  have heq : problem2H A = fun q ↦ ‖L q‖ ^ 2 := funext fun _ ↦ rfl
  rw [heq]
  have hcomp := (hasStrictFDerivAt_norm_sq (L p)).hasFDerivAt.comp p L.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_apply, nsmul_eq_mul, real_inner_smul_left, L, sub_apply, Nat.cast_ofNat]
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- Exact partial `y`-derivative of `problem2H A`. -/
theorem hasFDerivAt_problem2H_fst
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (z : PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (y : EuclideanSpace ℝ (Fin N₁)) :
    HasFDerivAt (fun u ↦ problem2H A (u, z))
      (innerSL ℝ ((2 : ℝ) • A.adjoint (A y - z))) y := by
  have hcomp := (hasFDerivAt_problem2H A (y, z)).comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) z y))
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, innerSL_apply_apply, inner_zero_right, add_zero]

/-- Partial `y`-gradient Lipschitz constant `2 * ‖A‖ ^ 2` for `problem2H A`. -/
theorem lipschitz_problem2H_grad₁_fst
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (z : PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (y₁ y₂ : EuclideanSpace ℝ (Fin N₁)) :
    ‖(2 : ℝ) • A.adjoint (A y₁ - z) - (2 : ℝ) • A.adjoint (A y₂ - z)‖ ≤
      (2 * ‖A‖ ^ 2) * ‖y₁ - y₂‖ := by
  have hdiff : (2 : ℝ) • A.adjoint (A y₁ - z) - (2 : ℝ) • A.adjoint (A y₂ - z) =
      (2 : ℝ) • A.adjoint (A (y₁ - y₂)) := by
    rw [← smul_sub, ← map_sub, show (A y₁ - z) - (A y₂ - z) = A (y₁ - y₂) by
      rw [map_sub]; abel]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * ‖A.adjoint (A (y₁ - y₂))‖
      ≤ 2 * (‖A.adjoint‖ * ‖A (y₁ - y₂)‖) :=
        mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (by norm_num)
    _ = 2 * (‖A‖ * ‖A (y₁ - y₂)‖) := by rw [ContinuousLinearMap.adjoint.norm_map A]
    _ ≤ 2 * (‖A‖ * (‖A‖ * ‖y₁ - y₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)) (by norm_num)
    _ = (2 * ‖A‖ ^ 2) * ‖y₁ - y₂‖ := by ring

/-- Global Lipschitz constant `2 * ‖A‖ * (‖A‖ + 1)` for `g₁(y, z) = 2 A*(A y - z)`. -/
theorem lipschitz_problem2H_grad₁
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (p q : EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    ‖(2 : ℝ) • A.adjoint (A p.1 - p.2) - (2 : ℝ) • A.adjoint (A q.1 - q.2)‖ ≤
      (2 * ‖A‖ * (‖A‖ + 1)) * ‖p - q‖ := by
  have hdiff : (2 : ℝ) • A.adjoint (A p.1 - p.2) - (2 : ℝ) • A.adjoint (A q.1 - q.2) =
      (2 : ℝ) • A.adjoint (A (p.1 - q.1) - (p.2 - q.2)) := by
    rw [← smul_sub, ← map_sub, show (A p.1 - p.2) - (A q.1 - q.2) = A (p.1 - q.1) - (p.2 - q.2) by
      rw [map_sub]; abel]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * ‖A.adjoint (A (p.1 - q.1) - (p.2 - q.2))‖
      ≤ 2 * (‖A.adjoint‖ * ‖A (p.1 - q.1) - (p.2 - q.2)‖) :=
        mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (by norm_num)
    _ = 2 * (‖A‖ * ‖A (p.1 - q.1) - (p.2 - q.2)‖) := by
        rw [ContinuousLinearMap.adjoint.norm_map A]
    _ ≤ 2 * (‖A‖ * (‖A (p.1 - q.1)‖ + ‖p.2 - q.2‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)) (by norm_num)
    _ ≤ 2 * (‖A‖ * (‖A‖ * ‖p.1 - q.1‖ + ‖p.2 - q.2‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add (A.le_opNorm _) le_rfl) (norm_nonneg _))
          (by norm_num)
    _ ≤ 2 * (‖A‖ * (‖A‖ * ‖p - q‖ + ‖p - q‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) (norm_nonneg _))
            (norm_snd_le (p - q))) (norm_nonneg _)) (by norm_num)
    _ = (2 * ‖A‖ * (‖A‖ + 1)) * ‖p - q‖ := by ring

end Problem2Model

/-! ### Closed-Form Thresholding Updates, Semialgebraic KL Property, and Convergence -/

section Problem2StepAndKL

variable {N₁ M : ℕ} {d : Fin M → ℕ}

/-- Exact quadratic completion identity rewriting a linearized proximal subproblem objective as a
scaled squared-distance proximal objective. -/
theorem proximal_lin_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} (hα : 0 < α) (y g u : E) :
    ⟪g, u - y⟫_ℝ + α / 2 * ‖u - y‖ ^ 2 =
      α * ((1 / 2 : ℝ) * ‖(y - (1 / α) • g) - u‖ ^ 2) - (1 / (2 * α)) * ‖g‖ ^ 2 := by
  have hα0 : α ≠ 0 := hα.ne'
  have hrew : (y - (1 / α) • g) - u = -((u - y) + (1 / α) • g) := by module
  rw [hrew, norm_neg, norm_add_sq_real, real_inner_smul_right, real_inner_comm (u - y) g,
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / α)]
  field_simp [hα0]
  ring

/-- Closed-form step characterization for `problem2Obj` under `PLAM-AM`: for `0 ≤ lam₁`,
`0 ≤ lam₂`, and `∀ k, 0 < α k`, `(y, z)` satisfies `IsPLAMAMSeq` if and only if each `y (k + 1)` is
the coordinatewise soft threshold `EuclideanSpace.softThreshold (lam₁ / α k)` and each `z (k + 1)`
is the group block soft threshold `Optimization.blockSoftThreshold (lam₂ / 2)`. -/
theorem isPLAMAMSeq_problem2_iff_eq_softThreshold
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (y : ℕ → EuclideanSpace ℝ (Fin N₁))
    (z : ℕ → PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    IsPLAMAMSeq (problem2H A) (fun p ↦ (2 : ℝ) • A.adjoint (A p.1 - p.2))
        (fun u ↦ (Optimization.weightedL1 lam₁ u : EReal))
        (fun v ↦ (Optimization.weightedGroupL21 lam₂ v : EReal)) α y z ↔
      ∀ k : ℕ,
        y (k + 1) = EuclideanSpace.softThreshold (lam₁ / α k)
          (y k - (1 / α k) • ((2 : ℝ) • A.adjoint (A (y k) - z k))) ∧
        z (k + 1) = Optimization.blockSoftThreshold (lam₂ / 2) (A (y (k + 1))) := by
  rw [isPLAMAMSeq_iff]
  refine forall_congr' fun k ↦ and_congr ?_ ?_
  · let w := y k - (1 / α k) • ((2 : ℝ) • A.adjoint (A (y k) - z k))
    have hαk : 0 < α k := hα k
    have hrewrite : ∀ u : EuclideanSpace ℝ (Fin N₁),
        (⟪(2 : ℝ) • A.adjoint (A (y k) - z k), u - y k⟫_ℝ + α k / 2 * ‖u - y k‖ ^ 2) +
          Optimization.weightedL1 lam₁ u =
        α k * ((1 / 2 : ℝ) * ‖w - u‖ ^ 2 + (lam₁ / α k) * ∑ i : Fin N₁, |u i|) -
          (1 / (2 * α k)) * ‖(2 : ℝ) • A.adjoint (A (y k) - z k)‖ ^ 2 := fun u ↦ by
      rw [proximal_lin_sq_eq hαk (y k) ((2 : ℝ) • A.adjoint (A (y k) - z k)) u,
        Optimization.weightedL1_def]
      field_simp [hαk.ne']
      ring
    have hmin_iff : IsMinOn (fun u ↦ ((⟪(2 : ℝ) • A.adjoint (A (y k) - z k), u - y k⟫_ℝ +
          α k / 2 * ‖u - y k‖ ^ 2 : ℝ) : EReal) +
          (Optimization.weightedL1 lam₁ u : EReal)) Set.univ (y (k + 1)) ↔
        ∀ u : EuclideanSpace ℝ (Fin N₁),
          (1 / 2 : ℝ) * ‖w - y (k + 1)‖ ^ 2 + (lam₁ / α k) * ∑ i : Fin N₁, |y (k + 1) i| ≤
            (1 / 2 : ℝ) * ‖w - u‖ ^ 2 + (lam₁ / α k) * ∑ i : Fin N₁, |u i| := by
      rw [isMinOn_iff]
      refine forall_congr' fun u ↦ ?_
      simp only [Set.mem_univ, forall_true_left, ← EReal.coe_add, EReal.coe_le_coe_iff, hrewrite]
      constructor
      · intro h
        exact le_of_mul_le_mul_left (by linarith) hαk
      · intro h
        linarith [mul_le_mul_of_nonneg_left h hαk.le]
    dsimp only
    rw [hmin_iff, EuclideanSpace.proximal_le_forall_iff_eq_softThreshold
      (div_nonneg hlam₁ hαk.le)]
  · have hmin_iff : IsMinOn (fun v ↦ (problem2H A (y (k + 1), v) : EReal) +
          (Optimization.weightedGroupL21 lam₂ v : EReal)) Set.univ (z (k + 1)) ↔
        IsMinOn (fun v ↦ (1 / (2 * (1 / 2 : ℝ))) * ‖v - A (y (k + 1))‖ ^ 2 +
          Optimization.weightedGroupL21 lam₂ v) Set.univ (z (k + 1)) := by
      simp only [isMinOn_iff, Set.mem_univ, forall_true_left, problem2H_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine forall_congr' fun v ↦ ?_
      rw [show (1 / (2 * (1 / 2 : ℝ)) : ℝ) = 1 by norm_num, one_mul, one_mul,
        norm_sub_rev (z (k + 1)), norm_sub_rev v]
    rw [hmin_iff, Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold
      (by norm_num) hlam₂, show (1 / 2 : ℝ) * lam₂ = lam₂ / 2 by ring]

/-- Constructive existence of `PLAM-AM` iterates for `problem2Obj` from any initialization
`(y₀, z₀)`. -/
theorem exists_isPLAMAMSeq_problem2
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (y₀ : EuclideanSpace ℝ (Fin N₁))
    (z₀ : PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :
    ∃ (y : ℕ → EuclideanSpace ℝ (Fin N₁))
      (z : ℕ → PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))),
      y 0 = y₀ ∧ z 0 = z₀ ∧
      IsPLAMAMSeq (problem2H A) (fun p ↦ (2 : ℝ) • A.adjoint (A p.1 - p.2))
        (fun u ↦ (Optimization.weightedL1 lam₁ u : EReal))
        (fun v ↦ (Optimization.weightedGroupL21 lam₂ v : EReal)) α y z := by
  let step :
      ℕ → EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))) →
      EuclideanSpace ℝ (Fin N₁) × PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))) :=
    fun k p ↦
      let yNext := EuclideanSpace.softThreshold (lam₁ / α k)
        (p.1 - (1 / α k) • ((2 : ℝ) • A.adjoint (A p.1 - p.2)))
      let zNext := Optimization.blockSoftThreshold (lam₂ / 2) (A yNext)
      (yNext, zNext)
  let seq : ℕ → EuclideanSpace ℝ (Fin N₁) ×
      PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))) :=
    Nat.rec (y₀, z₀) step
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2, rfl, rfl, ?_⟩
  rw [isPLAMAMSeq_problem2_iff_eq_softThreshold A hlam₁ hlam₂ hα]
  intro k
  exact ⟨rfl, rfl⟩

/-- Any everywhere-definable real-valued function in `Real.semialgebraicOMinimalStructure`
coerces to a `VariationalAnalysis.IsSemialgebraicEReal` function. -/
theorem isSemialgebraicEReal_of_isDefinableFun {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ f) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff]
  change Real.semialgebraicOMinimalStructure.IsDefinable
    {z : Fin (n + 1) → ℝ | (f (Fin.init z) : EReal) = (z (Fin.last n) : EReal)}
  exact hf.of_eq (Set.ext fun z ↦ by simp [EReal.coe_eq_coe_iff, eq_comm])

/-- Every linear functional on `Fin n → ℝ` is definable in `Real.semialgebraicOMinimalStructure`.
-/
theorem isDefinableFun_linearMap_apply {n : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (fun x ↦ L x) := by
  have hsum : ∀ s : Finset (Fin n),
      Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
        (fun x : Fin n → ℝ ↦ ∑ j ∈ s, x j * L (Pi.single j 1)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using Real.OMinimalStructure.IsDefinableFun.const
        (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) 0
    | insert a s ha ih =>
      have hterm := (Real.OMinimalStructure.IsDefinableFun.proj
        (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) a).mul
        (Real.OMinimalStructure.IsDefinableFun.const
          (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n)
          (L (Pi.single a 1)))
      exact (hterm.add ih).congr fun x _ ↦ by simp [Finset.sum_insert ha]
  refine (hsum Finset.univ).congr fun x _ ↦ ?_
  have hdecomp : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

/-- Finite sums of everywhere-definable functions in `Real.semialgebraicOMinimalStructure`
remain definable. -/
theorem isDefinableFun_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ (f i)) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin n → ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using Real.OMinimalStructure.IsDefinableFun.const
      (Real.OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure n) 0
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by
        simp [Finset.sum_insert ha]

omit N₁ M d in
private noncomputable def problem2CoordEquiv (N₁ M : ℕ) (d : Fin M → ℕ) :
    (Fin (N₁ + ∑ g : Fin M, d g) → ℝ) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
        PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :=
  let eLin : (Fin (N₁ + ∑ g : Fin M, d g) → ℝ) ≃ₗ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
        PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) :=
    { toFun := fun x ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ x (finSumFinEquiv (Sum.inl i))),
         WithLp.toLp 2 (fun g ↦ WithLp.toLp 2
          (fun j ↦ x (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨g, j⟩))))))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p k ↦ match finSumFinEquiv.symm k with
        | Sum.inl i => p.fst i
        | Sum.inr s => p.snd (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2
      left_inv := fun x ↦ by
        ext k
        dsimp only
        rcases h : finSumFinEquiv.symm k with i | s
        · have hk : finSumFinEquiv (Sum.inl i) = k := by
            rw [← h, Equiv.apply_symm_apply]
          change x (finSumFinEquiv (Sum.inl i)) = x k
          rw [hk]
        · have hk : finSumFinEquiv (Sum.inr s) = k := by
            rw [← h, Equiv.apply_symm_apply]
          change x (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm s).1,
            (finSigmaFinEquiv.symm s).2⟩))) = x k
          rw [Sigma.eta, Equiv.apply_symm_apply, hk]
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective
        refine Prod.ext ?_ ?_
        · ext i
          dsimp only
          rw [Equiv.symm_apply_apply]
          rfl
        · ext g j
          dsimp only
          rw [Equiv.symm_apply_apply]
          dsimp only
          have hsig : ∀ s : Σ a : Fin M, Fin (d a), s = ⟨g, j⟩ →
              (p.snd.ofLp s.1).ofLp s.2 = (p.snd.ofLp g).ofLp j := by
            rintro ⟨g', j'⟩ hs
            cases hs
            rfl
          exact hsig _ (Equiv.symm_apply_apply finSigmaFinEquiv ⟨g, j⟩) }
  { toLinearEquiv := eLin
    continuous_toFun := eLin.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Semialgebraic Kurdyka–Łojasiewicz property for `problem2Obj`: for any linear operator `A` and
weights `lam₁, lam₂ : ℝ`, `problem2Obj A lam₁ lam₂` satisfies `VariationalAnalysis.IsSubdiffKLFun`.
-/
theorem isSubdiffKLFun_problem2Obj
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    (lam₁ lam₂ : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (problem2Obj A lam₁ lam₂) := by
  let e := problem2CoordEquiv N₁ M d
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e ?_
  let D := Real.semialgebraicOMinimalStructure
  let nTot := N₁ + ∑ g : Fin M, d g
  have hU : D.IsDefinable (Set.univ : Set (Fin nTot → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D nTot
  have hy_coord : ∀ i : Fin N₁,
      D.IsDefinableFun Set.univ (fun x : Fin nTot → ℝ ↦ (e x).fst i) := fun i ↦
    isDefinableFun_linearMap_apply
      { toFun := fun x ↦ (e x).fst i, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
  have hz_coord : ∀ (g : Fin M) (j : Fin (d g)),
      D.IsDefinableFun Set.univ (fun x : Fin nTot → ℝ ↦ (e x).snd g j) := fun g j ↦
    isDefinableFun_linearMap_apply
      { toFun := fun x ↦ (e x).snd g j, map_add' := fun _ _ ↦ by simp,
        map_smul' := fun _ _ ↦ by simp }
  have hres_coord : ∀ (g : Fin M) (j : Fin (d g)),
      D.IsDefinableFun Set.univ (fun x : Fin nTot → ℝ ↦ (A (e x).fst - (e x).snd) g j) :=
    fun g j ↦ isDefinableFun_linearMap_apply
      { toFun := fun x ↦ (A (e x).fst - (e x).snd) g j,
        map_add' := fun x₁ x₂ ↦ by simp; ring,
        map_smul' := fun c x ↦ by simp; ring }
  have hl1 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin nTot → ℝ ↦ (Optimization.weightedL1 lam₁ (e x).fst : EReal)) := by
    refine isSemialgebraicEReal_of_isDefinableFun ?_
    have hsum := isDefinableFun_finset_sum Finset.univ (fun i x ↦ |(e x).fst i|)
      fun i _ ↦ (hy_coord i).abs
    exact ((Real.OMinimalStructure.IsDefinableFun.const hU lam₁).mul hsum).congr fun x _ ↦ by
      rw [Optimization.weightedL1_def]
  have hH : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin nTot → ℝ ↦ (problem2H A ((e x).fst, (e x).snd) : EReal)) := by
    refine isSemialgebraicEReal_of_isDefinableFun ?_
    have hsum : D.IsDefinableFun Set.univ (fun x : Fin nTot → ℝ ↦
        ∑ g : Fin M, ∑ j : Fin (d g), ((A (e x).fst - (e x).snd) g j) ^ 2) :=
      isDefinableFun_finset_sum Finset.univ _ fun g _ ↦
        isDefinableFun_finset_sum Finset.univ _ fun j _ ↦
          ((hres_coord g j).mul (hres_coord g j)).congr fun x _ ↦ by ring
    exact hsum.congr fun x _ ↦ by
      rw [problem2H_apply, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
  have hl21 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin nTot → ℝ ↦ (Optimization.weightedGroupL21 lam₂ (e x).snd : EReal)) := by
    refine isSemialgebraicEReal_of_isDefinableFun ?_
    have hblk : ∀ g : Fin M,
        D.IsDefinableFun Set.univ (fun x : Fin nTot → ℝ ↦ ‖(e x).snd g‖) := fun g ↦ by
      have hsq : D.IsDefinableFun Set.univ
          (fun x : Fin nTot → ℝ ↦ ∑ j : Fin (d g), ((e x).snd g j) ^ 2) :=
        isDefinableFun_finset_sum Finset.univ _ fun j _ ↦
          ((hz_coord g j).mul (hz_coord g j)).congr fun x _ ↦ by ring
      exact (hsq.sqrt fun x _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).congr fun x _ ↦ by
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
    have hsum := isDefinableFun_finset_sum Finset.univ (fun g x ↦ ‖(e x).snd g‖)
      fun g _ ↦ hblk g
    exact ((Real.OMinimalStructure.IsDefinableFun.const hU lam₂).mul hsum).congr fun x _ ↦ by
      rw [Optimization.weightedGroupL21_def]
  have hcomp : (problem2Obj A lam₁ lam₂ ∘ e) =
      fun x ↦ ((Optimization.weightedL1 lam₁ (e x).fst : EReal) +
        (problem2H A ((e x).fst, (e x).snd) : EReal)) +
        (Optimization.weightedGroupL21 lam₂ (e x).snd : EReal) := by
    ext x
    simp only [Function.comp_apply, problem2Obj_def, twoBlockCompositeObj_def]
  rw [hcomp]
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_add hl1 hH) hl21

/-- Global finite-length Kurdyka–Łojasiewicz convergence for `problem2Obj` under `PLAM-AM`: if
`0 < lam₁`, `0 < lam₂`, and the `PLAM` stepsizes satisfy `2 * ‖A‖ ^ 2 + ν_min ≤ α k ≤ α_max`
(`0 < ν_min`), then every `IsPLAMAMSeq` sequence is bounded, has finite length
`Summable (fun k ↦ ‖x^{k+1} - x^k‖)`, and converges to a limiting critical point of
`problem2Obj A lam₁ lam₂`. -/
theorem plamam_problem2_kl_tendsto
    (A : EuclideanSpace ℝ (Fin N₁) →L[ℝ] PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g))))
    {lam₁ lam₂ ν_min α_max : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hν_pos : 0 < ν_min)
    {α : ℕ → ℝ} (hα_lb : ∀ k, 2 * ‖A‖ ^ 2 + ν_min ≤ α k) (hα_ub : ∀ k, α k ≤ α_max)
    {y : ℕ → EuclideanSpace ℝ (Fin N₁)}
    {z : ℕ → PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))}
    (hseq : IsPLAMAMSeq (problem2H A) (fun p ↦ (2 : ℝ) • A.adjoint (A p.1 - p.2))
      (fun u ↦ (Optimization.weightedL1 lam₁ u : EReal))
      (fun v ↦ (Optimization.weightedGroupL21 lam₂ v : EReal)) α y z) :
    Summable (fun k ↦ ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖) ∧
      ∃ x_star : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
          PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))),
        Tendsto (fun k ↦ WithLp.toLp 2 (y k, z k)) atTop (𝓝 x_star) ∧
        (0 : WithLp 2 (EuclideanSpace ℝ (Fin N₁) ×
            PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (problem2Obj A lam₁ lam₂) x_star := by
  let Y := EuclideanSpace ℝ (Fin N₁)
  let Z := PiLp 2 (fun g : Fin M ↦ EuclideanSpace ℝ (Fin (d g)))
  let Φ := problem2Obj A lam₁ lam₂
  let f : Y → EReal := fun u ↦ (Optimization.weightedL1 lam₁ u : EReal)
  let g : Z → EReal := fun v ↦ (Optimization.weightedGroupL21 lam₂ v : EReal)
  let g₁ : Y × Z → Y := fun p ↦ (2 : ℝ) • A.adjoint (A p.1 - p.2)
  let g₂ : Y × Z → Z := fun p ↦ (2 : ℝ) • (p.2 - A p.1)
  let φ : ℕ → Y → ℝ := fun k u ↦ α k / 2 * ‖u‖ ^ 2 - problem2H A (u, z k)
  let ψ : ℕ → Z → ℝ := fun _ _ ↦ 0
  have hα_pos : ∀ k, 0 < α k := fun k ↦ by
    have hnn : 0 ≤ 2 * ‖A‖ ^ 2 := by positivity
    linarith [hα_lb k]
  have hbreq : IsBregmanAMSeq (problem2H A) f g φ ψ y z :=
    (isBregmanAMSeq_plamam_iff_isPLAMAMSeq f g α y z
      (fun w u ↦ hasFDerivAt_problem2H_fst A w u)).2 hseq
  have hφ_sc : ∀ k, StrongConvexOn Set.univ ν_min (φ k) := fun k ↦
    (strongConvexOn_plamKernel (L := 2 * ‖A‖ ^ 2) (fun u ↦ hasFDerivAt_problem2H_fst A (z k) u)
      (fun u₁ u₂ ↦ lipschitz_problem2H_grad₁_fst A (z k) u₁ u₂)).mono
      (by linarith [hα_lb k])
  have hφ_conv : ∀ k, ConvexOn ℝ Set.univ (φ k) := fun k ↦
    strongConvexOn_zero.mp ((hφ_sc k).mono hν_pos.le)
  have hψ_conv : ∀ k, ConvexOn ℝ Set.univ (ψ k) := fun _ ↦ convexOn_const 0 convex_univ
  have hφ_diff : ∀ k u, DifferentiableAt ℝ (φ k) u := fun k u ↦ by
    have hq : DifferentiableAt ℝ (fun w : Y ↦ α k / 2 * ‖w‖ ^ 2) u :=
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_smul (α k / 2)).differentiableAt
    exact hq.sub (hasFDerivAt_problem2H_fst A (z k) u).differentiableAt
  have hψ_diff : ∀ k v, DifferentiableAt ℝ (ψ k) v := fun _ _ ↦ differentiableAt_const 0
  have hdesc_mono : ∀ k, Φ (WithLp.toLp 2 (y (k + 1), z (k + 1))) ≤
      Φ (WithLp.toLp 2 (y k, z k)) := fun k ↦ by
    have hm := bregmanAM_monotone_descent hbreq hφ_conv hψ_conv
      (fun j ↦ hφ_diff j (y j)) (fun j ↦ hψ_diff j (z j)) k
    exact hm.1.trans hm.2
  have hbdd : Bornology.IsBounded (Set.range fun k ↦ WithLp.toLp 2 (y k, z k)) := by
    let C : ℝ := (Φ (WithLp.toLp 2 (y 0, z 0))).toReal
    let R : ℝ := Real.sqrt ((max C 0 / lam₁) ^ 2 + (max C 0 / lam₂) ^ 2)
    have hC_eq : Φ (WithLp.toLp 2 (y 0, z 0)) = (C : EReal) := by
      dsimp [C, Φ]; rw [problem2Obj_apply, EReal.toReal_coe]
    have hle_C : ∀ k, Φ (WithLp.toLp 2 (y k, z k)) ≤ (C : EReal) := fun k ↦ by
      rw [← hC_eq]
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hdesc_mono k).trans ih
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (Y × Z))]
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact coercive_problem2Obj A hlam₁ hlam₂ C (hle_C k)
  have hL_φ : ∀ k u₁ u₂, ‖gradient (φ k) u₁ - gradient (φ k) u₂‖ ≤
      (|α k| + 2 * ‖A‖ ^ 2) * ‖u₁ - u₂‖ := fun k u₁ u₂ ↦ by
    have hgrad : ∀ u : Y, gradient (φ k) u = α k • u - g₁ (u, z k) := fun u ↦ by
      have hq : HasFDerivAt (fun w : Y ↦ α k / 2 * ‖w‖ ^ 2) (innerSL ℝ (α k • u)) u := by
        have h1 := (hasFDerivAt_half_norm_sq u).const_smul (α k)
        convert h1 using 1
        · ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring
        · ext v; simp [innerSL_apply_apply]
      have hfd : HasFDerivAt (φ k) (innerSL ℝ (α k • u - g₁ (u, z k))) u := by
        have hsub : innerSL ℝ (α k • u) - innerSL ℝ (g₁ (u, z k)) =
            innerSL ℝ (α k • u - g₁ (u, z k)) := by
          ext v; simp [innerSL_apply_apply]
        rw [← hsub]
        exact hq.sub (hasFDerivAt_problem2H_fst A (z k) u)
      rw [hfd.hasGradientAt.gradient]
      exact (InnerProductSpace.toDual ℝ Y).injective (by
        rw [LinearIsometryEquiv.apply_symm_apply]
        ext w
        simp [InnerProductSpace.toDual_apply_apply])
    rw [hgrad u₁, hgrad u₂]
    exact lipschitz_gradient_plamKernel
      (fun a b ↦ lipschitz_problem2H_grad₁_fst A (z k) a b) u₁ u₂
  have hL_ψ : ∀ k v₁ v₂, ‖gradient (ψ k) v₁ - gradient (ψ k) v₂‖ ≤ 0 * ‖v₁ - v₂‖ :=
    fun k v₁ v₂ ↦ by
      have h0 : ∀ v : Z, gradient (ψ k) v = 0 := fun v ↦
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).hasGradientAt.gradient.trans (map_zero _)
      simp [h0]
  let L_max := α_max + 2 * ‖A‖ ^ 2
  have hL_bd : ∀ k, |α k| + 2 * ‖A‖ ^ 2 ≤ L_max ∧ (0 : ℝ) ≤ L_max := fun k ↦ by
    have hα_abs : |α k| = α k := abs_of_pos (hα_pos k)
    have hnn : 0 ≤ 2 * ‖A‖ ^ 2 := by positivity
    have hα_max_nn : 0 ≤ α_max := (hα_pos k).le.trans (hα_ub k)
    refine ⟨?_, by positivity⟩
    rw [hα_abs]
    linarith [hα_ub k]
  have hstep_eq := (isPLAMAMSeq_problem2_iff_eq_softThreshold A hlam₁.le hlam₂.le hα_pos y z).1 hseq
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      Φ (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((a * ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) -
          WithLp.toLp 2 (y k, z k)‖ ^ 2 : ℝ) : EReal) ≤
        Φ (WithLp.toLp 2 (y k, z k)) := by
    refine ⟨min (ν_min / 2) 1, lt_min (half_pos hν_pos) zero_lt_one, fun k ↦ ?_⟩
    have hy_step : Φ (WithLp.toLp 2 (y (k + 1), z k)) +
        ((ν_min / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
        Φ (WithLp.toLp 2 (y k, z k)) := by
      have hy_min := (hbreq k).1 (Set.mem_univ (y k))
      change (problem2H A (y (k + 1), z k) : EReal) + f (y (k + 1)) +
          (bregmanDivergence (φ k) (y (k + 1)) (y k) : EReal) ≤
          (problem2H A (y k, z k) : EReal) + f (y k) +
            (bregmanDivergence (φ k) (y k) (y k) : EReal) at hy_min
      rw [bregmanDivergence_self, EReal.coe_zero, add_zero] at hy_min
      have hB := bregmanDivergence_ge_half_mul_norm_sq (hφ_sc k)
        (Set.mem_univ (y (k + 1))) (Set.mem_univ (y k)) (hφ_diff k (y k))
      have h1 : (problem2H A (y (k + 1), z k) : EReal) + f (y (k + 1)) +
          ((ν_min / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
          (problem2H A (y k, z k) : EReal) + f (y k) :=
        (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hB)).trans hy_min
      have h2 := add_le_add h1 (le_refl (g (z k)))
      dsimp only [Φ, problem2Obj_def]
      simp only [twoBlockCompositeObj_apply]
      have hl : ((problem2H A (y (k + 1), z k) : EReal) + f (y (k + 1)) +
          ((ν_min / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal)) + g (z k) =
          (f (y (k + 1)) + (problem2H A (y (k + 1), z k) : EReal) + g (z k)) +
          ((ν_min / 2 * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) := by ac_rfl
      have hr : ((problem2H A (y k, z k) : EReal) + f (y k)) + g (z k) =
          f (y k) + (problem2H A (y k, z k) : EReal) + g (z k) := by ac_rfl
      rwa [hl, hr] at h2
    have hz_step : Φ (WithLp.toLp 2 (y (k + 1), z (k + 1))) +
        ((1 * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤
        Φ (WithLp.toLp 2 (y (k + 1), z k)) := by
      have hz_eq : z (k + 1) = Optimization.blockSoftThreshold (lam₂ / 2) (A (y (k + 1))) :=
        (hstep_eq k).2
      have hgap := Optimization.prox_gap_blockSoftThreshold (div_nonneg hlam₂.le zero_le_two)
        (A (y (k + 1))) (z k)
      have hgap2 : ‖A (y (k + 1)) - z (k + 1)‖ ^ 2 +
          Optimization.weightedGroupL21 lam₂ (z (k + 1)) + ‖z (k + 1) - z k‖ ^ 2 ≤
          ‖A (y (k + 1)) - z k‖ ^ 2 + Optimization.weightedGroupL21 lam₂ (z k) := by
        have hm := mul_le_mul_of_nonneg_left hgap zero_le_two
        rw [← hz_eq] at hm
        simp only [Optimization.weightedGroupL21_def] at hm ⊢
        rw [norm_sub_rev (z k) (z (k + 1))] at hm
        linarith
      dsimp only [Φ]
      rw [problem2Obj_apply, problem2Obj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    have hnorm_sq : ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ ^ 2 =
        ‖y (k + 1) - y k‖ ^ 2 + ‖z (k + 1) - z k‖ ^ 2 := by
      have hsub : WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k) =
          WithLp.toLp 2 (y (k + 1) - y k, z (k + 1) - z k) := rfl
      rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
      rfl
    have hcomb : min (ν_min / 2) 1 *
        ‖WithLp.toLp 2 (y (k + 1), z (k + 1)) - WithLp.toLp 2 (y k, z k)‖ ^ 2 ≤
        ν_min / 2 * ‖y (k + 1) - y k‖ ^ 2 + 1 * ‖z (k + 1) - z k‖ ^ 2 := by
      rw [hnorm_sq, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    dsimp only [Φ] at hy_step hz_step ⊢
    rw [problem2Obj_apply, problem2Obj_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hy_step hz_step ⊢
    linarith
  have hrel := bregmanAM_relative_error_uniform hbreq
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨0, EReal.coe_ne_top _⟩ ⟨0, EReal.coe_ne_top _⟩
    (continuous_coe_real_ereal.comp (Optimization.continuous_weightedL1 lam₁)).lowerSemicontinuous
    (continuous_coe_real_ereal.comp
      (Optimization.continuous_weightedGroupL21 lam₂)).lowerSemicontinuous
    (fun p ↦ ((contDiff_problem2H A).of_le le_top).contDiffAt)
    (hasFDerivAt_problem2H A) hφ_diff hψ_diff hL_φ hL_ψ hL_bd
    (fun _ _ ↦ ⟨2 * ‖A‖ * (‖A‖ + 1), by positivity, fun u _ v _ ↦
      lipschitz_problem2H_grad₁ A u v⟩) hbdd
  have hH3 : ∀ (p : WithLp 2 (Y × Z)) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto ((fun k ↦ WithLp.toLp 2 (y k, z k)) ∘ σ) atTop (𝓝 p) →
      Φ p ≠ ⊤ ∧ Tendsto (fun j ↦ (Φ (WithLp.toLp 2 (y (σ j), z (σ j)))).toReal) atTop
        (𝓝 (Φ p).toReal) := fun p σ _ hp_lim ↦
    ⟨problem2Obj_ne_top A lam₁ lam₂ p,
      ((continuous_problem2Obj_toReal A lam₁ lam₂).tendsto p).comp hp_lim⟩
  obtain ⟨_, _, hsumm, x_star, hx_lim, hcrit⟩ :=
    TauCeti.summable_norm_sub_and_tendsto_of_kl_descent
      (problem2Obj_ne_bot A lam₁ lam₂)
      (isSubdiffKLFun_problem2Obj A lam₁ lam₂)
      hbdd (fun k ↦ problem2Obj_ne_top A lam₁ lam₂ _)
      hH1 hrel hH3
  exact ⟨hsumm, x_star, hx_lim, hcrit⟩

end Problem2StepAndKL

end Papers.arxiv_1605_08290
