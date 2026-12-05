module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import Papers.arxiv_1607_02184.GeometricSepAnalytic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Box Primitives and Packing Bounds for Vaidya's Algorithm

Provides the coordinate-box distance and bounding-box Real-RAM primitives (`boxesDistInf`,
`boxesDistInfM`, `boxBBoxM`), together with the two dimension-dependent packing lemmas underlying
Vaidya's all-nearest-neighbors algorithm (`main.tex:526-527`) in any `CoordSpace d E`:

1. **Volume packing** (`vaidya_box_packing_card_le`): any collection of pairwise interior-disjoint
   unshrunk boxes of side `≥ W / 2` within `L_∞`-distance `≤ R · W` of a `W`-box has cardinality
   at most `(4 R + 4)^d`.
2. **Cone packing** (`vaidya_far_attractors_card_le`): any collection of input points `p_i` at
   distance `> 10 M_U W` from a reference point `x₀` with `dist(p_i, x₀) ≤ δ_i + 2 M_U W` has
   cardinality at most `24^d`.

## Main definitions

* `axisGap`, `boxesDistInf`, `boxesDistInfM`, `boxBBoxM`.
* `vaidyaNearCap`, `vaidyaSurvCap`: explicit constant bounds on `|Near(b)|` and surviving
  attractors in `CoordSpace d E`.

## Main results

* `eval_boxesDistInfM`, `cost_boxesDistInfM`, `eval_boxBBoxM`, `cost_boxBBoxM`.
* `boxesDistInf_le_ML_mul_dist`, `dist_le_MU_mul_dmax`.
* `vaidya_box_packing_card_le`, `vaidya_far_attractors_card_le`,
  `vaidya_surviving_attractors_card_le`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow MeasureTheory

/-! ### Coordinate-Box Gap, `L_∞` Distance, and Bounding Box in `RealM` -/

section BoxPrimitives

/-- Coordinate gap between two closed intervals `[lo₁, hi₁]` and `[lo₂, hi₂]`. -/
def axisGap (lo₁ hi₁ lo₂ hi₂ : ℝ) : ℝ :=
  max 0 (max (lo₁ - hi₂) (lo₂ - hi₁))

theorem axisGap_nonneg (lo₁ hi₁ lo₂ hi₂ : ℝ) : 0 ≤ axisGap lo₁ hi₁ lo₂ hi₂ :=
  le_max_left _ _

theorem axisGap_comm (lo₁ hi₁ lo₂ hi₂ : ℝ) :
    axisGap lo₁ hi₁ lo₂ hi₂ = axisGap lo₂ hi₂ lo₁ hi₁ := by
  simp only [axisGap, max_comm (lo₁ - hi₂)]

theorem axisGap_mono {lo₁ hi₁ lo₁' hi₁' lo₂ hi₂ : ℝ}
    (hlo : lo₁ ≤ lo₁') (hhi : hi₁' ≤ hi₁) :
    axisGap lo₁ hi₁ lo₂ hi₂ ≤ axisGap lo₁' hi₁' lo₂ hi₂ := by
  unfold axisGap
  apply max_le_max_left
  exact max_le_max (by linarith) (by linarith)

theorem axisGap_le_abs {lo₁ hi₁ lo₂ hi₂ x y : ℝ}
    (hx₁ : lo₁ ≤ x) (hx₂ : x ≤ hi₁) (hy₁ : lo₂ ≤ y) (hy₂ : y ≤ hi₂) :
    axisGap lo₁ hi₁ lo₂ hi₂ ≤ |x - y| := by
  unfold axisGap
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact (show lo₁ - hi₂ ≤ x - y by linarith).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (show lo₂ - hi₁ ≤ y - x by linarith).trans (le_abs_self _)

/-- `L_∞` distance between two closed axis-aligned boxes `[lo₁, hi₁]` and `[lo₂, hi₂]` in `ℝ^d`. -/
def boxesDistInf {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ) : ℝ :=
  (List.finRange d).foldl (fun acc a ↦ max acc (axisGap (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a))) 0

private theorem foldl_max_spec {α : Type*} (L : List α) (g : α → ℝ) (init : ℝ) :
    init ≤ L.foldl (fun acc a ↦ max acc (g a)) init ∧
    (∀ a ∈ L, g a ≤ L.foldl (fun acc a ↦ max acc (g a)) init) ∧
    (∀ t, init ≤ t → (∀ a ∈ L, g a ≤ t) → L.foldl (fun acc a ↦ max acc (g a)) init ≤ t) := by
  induction L generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init (g x))
    refine ⟨(le_max_left _ _).trans h1, fun a ha ↦ ?_, fun t ht hall ↦ ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact (le_max_right _ _).trans h1
      · exact h2 a ha'
    · exact h3 t (max_le ht (hall x List.mem_cons_self))
        (fun a ha' ↦ hall a (List.mem_cons_of_mem _ ha'))

theorem boxesDistInf_nonneg {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ) :
    0 ≤ boxesDistInf lo₁ hi₁ lo₂ hi₂ :=
  (foldl_max_spec (List.finRange d) _ 0).1

theorem axisGap_le_boxesDistInf {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ) (a : Fin d) :
    axisGap (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a) ≤ boxesDistInf lo₁ hi₁ lo₂ hi₂ :=
  (foldl_max_spec (List.finRange d) (fun a ↦ axisGap (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a)) 0).2.1
    a (List.mem_finRange a)

theorem boxesDistInf_le_iff {d : ℕ} {lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ} {t : ℝ} :
    boxesDistInf lo₁ hi₁ lo₂ hi₂ ≤ t ↔
      0 ≤ t ∧ ∀ a : Fin d, axisGap (lo₁ a) (hi₁ a) (lo₂ a) (hi₂ a) ≤ t := by
  constructor
  · intro h
    exact ⟨(boxesDistInf_nonneg lo₁ hi₁ lo₂ hi₂).trans h,
      fun a ↦ (axisGap_le_boxesDistInf lo₁ hi₁ lo₂ hi₂ a).trans h⟩
  · rintro ⟨ht0, hall⟩
    exact (foldl_max_spec (List.finRange d) _ 0).2.2 t ht0 (fun a _ ↦ hall a)

theorem boxesDistInf_comm {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ) :
    boxesDistInf lo₁ hi₁ lo₂ hi₂ = boxesDistInf lo₂ hi₂ lo₁ hi₁ := by
  apply le_antisymm
  · rw [boxesDistInf_le_iff]
    refine ⟨boxesDistInf_nonneg _ _ _ _, fun a ↦ ?_⟩
    rw [axisGap_comm]
    exact axisGap_le_boxesDistInf _ _ _ _ a
  · rw [boxesDistInf_le_iff]
    refine ⟨boxesDistInf_nonneg _ _ _ _, fun a ↦ ?_⟩
    rw [axisGap_comm]
    exact axisGap_le_boxesDistInf _ _ _ _ a

theorem boxesDistInf_mono {d : ℕ} {lo₁ hi₁ lo₁' hi₁' lo₂ hi₂ : Fin d → ℝ}
    (h : ∀ a, lo₁ a ≤ lo₁' a ∧ hi₁' a ≤ hi₁ a) :
    boxesDistInf lo₁ hi₁ lo₂ hi₂ ≤ boxesDistInf lo₁' hi₁' lo₂ hi₂ := by
  rw [boxesDistInf_le_iff]
  refine ⟨boxesDistInf_nonneg _ _ _ _, fun a ↦ ?_⟩
  exact (axisGap_mono (h a).1 (h a).2).trans (axisGap_le_boxesDistInf _ _ _ _ a)

theorem boxesDistInf_le_ML_mul_dist {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) {lo₁ hi₁ lo₂ hi₂ : Fin d → ℝ} {x y : E}
    (hx : ∀ a, lo₁ a ≤ CS.equiv x a ∧ CS.equiv x a ≤ hi₁ a)
    (hy : ∀ a, lo₂ a ≤ CS.equiv y a ∧ CS.equiv y a ≤ hi₂ a) :
    boxesDistInf lo₁ hi₁ lo₂ hi₂ ≤ (CS.ML : ℝ) * dist x y := by
  rw [boxesDistInf_le_iff]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun a ↦ ?_⟩
  have h1 := axisGap_le_abs (hx a).1 (hx a).2 (hy a).1 (hy a).2
  have h2 := CS.hLower (x - y) a
  rw [map_sub, Pi.sub_apply, ← dist_eq_norm] at h2
  exact h1.trans h2

theorem dist_le_MU_mul_dmax {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (CS : CoordSpace d E) {lo hi : Fin d → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hdmax : ∀ a, hi a - lo a ≤ W) {x y : E}
    (hx : ∀ a, lo a ≤ CS.equiv x a ∧ CS.equiv x a ≤ hi a)
    (hy : ∀ a, lo a ≤ CS.equiv y a ∧ CS.equiv y a ≤ hi a) :
    dist x y ≤ (CS.MU : ℝ) * W := by
  rw [dist_eq_norm]
  refine CS.hUpper (x - y) W hW fun a ↦ ?_
  rw [map_sub, Pi.sub_apply, abs_le]
  have hx' := hx a; have hy' := hy a; have hwa := hdmax a
  exact ⟨by linarith, by linarith⟩

/-- Compute `boxesDistInf` between two `Vector R d` boxes in `O(d)` Real-RAM queries. -/
def boxesDistInfM {R Q : Type} {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Vector R d) : RealM R Q R := do
  let z ← rOfNat 0
  forFinM d z fun a acc ↦ do
    let d1 ← rSub (vget lo₁ a) (vget hi₂ a)
    let d2 ← rSub (vget lo₂ a) (vget hi₁ a)
    let g1 ← rMax d1 d2
    let g ← rMax z g1
    rMax acc g

theorem eval_boxesDistInfM {Q : Type} (inp : Q → ℝ) {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Vector ℝ d) :
    (boxesDistInfM (Q := Q) lo₁ hi₁ lo₂ hi₂).eval (RealOp.honest inp) =
      boxesDistInf (vget lo₁) (vget hi₁) (vget lo₂) (vget hi₂) := by
  let step : Fin d → ℝ → RealM ℝ Q ℝ := fun a acc ↦ do
    let d1 ← rSub (vget lo₁ a) (vget hi₂ a)
    let d2 ← rSub (vget lo₂ a) (vget hi₁ a)
    let g1 ← rMax d1 d2
    let g ← rMax (0 : ℝ) g1
    rMax acc g
  have hloop : ∀ (k : ℕ) (hk : k ≤ d),
      (forFinAux d step k hk (0 : ℝ)).eval (RealOp.honest inp) =
        ((List.finRange d).take k).foldl
          (fun acc a ↦
            max acc (axisGap (vget lo₁ a) (vget hi₁ a) (vget lo₂ a) (vget hi₂ a))) 0 := by
    intro k hk
    induction k with
    | zero => simp [eval_forFinAux_zero]
    | succ k ih =>
      rw [eval_forFinAux_succ, ih (Nat.le_of_succ_le hk)]
      have htake : (List.finRange d).take (k + 1) = (List.finRange d).take k ++ [⟨k, hk⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk)]
        simp [List.getElem_finRange]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [step, axisGap]
  unfold boxesDistInfM
  simp only [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero]
  change (forFinM d (0 : ℝ) step).eval (RealOp.honest inp) = _
  rw [eval_forFinM, hloop d le_rfl]
  have htake : (List.finRange d).take d = List.finRange d := by simp
  rw [htake]; rfl

theorem cost_boxesDistInfM {Q : Type} (inp : Q → ℝ) {d : ℕ} (lo₁ hi₁ lo₂ hi₂ : Vector ℝ d) :
    (boxesDistInfM (Q := Q) lo₁ hi₁ lo₂ hi₂).countQueries (RealOp.honest inp) ≤ d * 6 + 1 := by
  unfold boxesDistInfM
  simp only [FreeM.countQueries_bind, eval_rOfNat, Nat.cast_zero, cost_rOfNat]
  have h1 := cost_forFinM_le (Q := Q) inp (n := d) (B := 5) (init := (0 : ℝ))
    (f := fun a acc ↦ do
      let d1 ← rSub (vget lo₁ a) (vget hi₂ a)
      let d2 ← rSub (vget lo₂ a) (vget hi₁ a)
      let g1 ← rMax d1 d2
      let g ← rMax (0 : ℝ) g1
      rMax acc g)
    (fun _ _ ↦ by simp)
  omega

/-- Compute the tight bounding box `(lo, hi)`, maximum side length `dmax`, and maximizing axis
`longAxis` of a nonempty box from its `d`-axis DLL endpoints in `O(d)` Real-RAM queries. -/
def boxBBoxM {R Q : Type} {n d : ℕ} (hd : 1 ≤ d)
    (coordM : Fin n → Fin d → RealM R Q R)
    (heads tails : Vector (Option (Fin n)) d) (fallback : Fin n) :
    RealM R Q (Vector R d × Vector R d × R × Fin d) := do
  let z ← rOfNat 0
  let a0 : Fin d := ⟨0, hd⟩
  let lo0 ← coordM ((vget heads a0).getD fallback) a0
  let hi0 ← coordM ((vget tails a0).getD fallback) a0
  let sp0 ← rSub hi0 lo0
  forFinM d (Vector.replicate d z, Vector.replicate d z, sp0, a0) fun a st ↦ do
    let loa ← coordM ((vget heads a).getD fallback) a
    let hia ← coordM ((vget tails a).getD fallback) a
    let spa ← rSub hia loa
    let better ← rLt st.2.2.1 spa
    let dmax' := if better then spa else st.2.2.1
    let axis' := if better then a else st.2.2.2
    pure (vset st.1 a loa, vset st.2.1 a hia, dmax', axis')

theorem boxBBoxM_spec_and_cost {Q : Type} (inp : Q → ℝ) {n d Bc : ℕ} (hd : 1 ≤ d)
    {coords : Fin n → Fin d → ℝ} {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc_ev : ∀ v a, (coordM v a).eval (RealOp.honest inp) = coords v a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (heads tails : Vector (Option (Fin n)) d) (fallback : Fin n) :
    let res := (boxBBoxM hd coordM heads tails fallback).eval (RealOp.honest inp)
    (∀ a, vget res.1 a = coords ((vget heads a).getD fallback) a) ∧
    (∀ a, vget res.2.1 a = coords ((vget tails a).getD fallback) a) ∧
    (∀ a, vget res.2.1 a - vget res.1 a ≤ res.2.2.1) ∧
    (vget res.2.1 res.2.2.2 - vget res.1 res.2.2.2 = res.2.2.1) ∧
    (boxBBoxM hd coordM heads tails fallback).countQueries (RealOp.honest inp) ≤
      d * (2 * Bc + 3) + (2 * Bc + 2) := by
  classical
  let a0 : Fin d := ⟨0, hd⟩
  let loF : Fin d → ℝ := fun a ↦ coords ((vget heads a).getD fallback) a
  let hiF : Fin d → ℝ := fun a ↦ coords ((vget tails a).getD fallback) a
  let sp0 : ℝ := hiF a0 - loF a0
  let step : Fin d → (Vector ℝ d × Vector ℝ d × ℝ × Fin d) →
      RealM ℝ Q (Vector ℝ d × Vector ℝ d × ℝ × Fin d) := fun a st ↦ do
    let loa ← coordM ((vget heads a).getD fallback) a
    let hia ← coordM ((vget tails a).getD fallback) a
    let spa ← rSub hia loa
    let better ← rLt st.2.2.1 spa
    let dmax' := if better then spa else st.2.2.1
    let axis' := if better then a else st.2.2.2
    pure (vset st.1 a loa, vset st.2.1 a hia, dmax', axis')
  let init : Vector ℝ d × Vector ℝ d × ℝ × Fin d :=
    (Vector.replicate d 0, Vector.replicate d 0, sp0, a0)
  have hloop : ∀ (k : ℕ) (hk : k ≤ d),
      let st := (forFinAux d step k hk init).eval (RealOp.honest inp)
      (∀ a : Fin d, a.val < k → vget st.1 a = loF a ∧ vget st.2.1 a = hiF a) ∧
      (∀ a : Fin d, a.val < k → hiF a - loF a ≤ st.2.2.1) ∧
      (hiF st.2.2.2 - loF st.2.2.2 = st.2.2.1) := by
    intro k hk
    induction k with
    | zero =>
      simp only [eval_forFinAux_zero]
      exact ⟨fun a ha ↦ by omega, fun a ha ↦ by omega, rfl⟩
    | succ k ih =>
      obtain ⟨hset, hle, heq⟩ := ih (Nat.le_of_succ_le hk)
      set prev := (forFinAux d step k (Nat.le_of_succ_le hk) init).eval (RealOp.honest inp)
      let ak : Fin d := ⟨k, hk⟩
      have hev : (forFinAux d step (k + 1) hk init).eval (RealOp.honest inp) =
          (vset prev.1 ak (loF ak), vset prev.2.1 ak (hiF ak),
            if prev.2.2.1 < hiF ak - loF ak then hiF ak - loF ak else prev.2.2.1,
            if prev.2.2.1 < hiF ak - loF ak then ak else prev.2.2.2) := by
        rw [eval_forFinAux_succ]
        simp [step, prev, hc_ev, loF, hiF, ak]
      refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, ?_⟩
      · rw [hev]
        by_cases hak : a = ak
        · subst hak; simp [vget_vset_self]
        · have ha_lt : a.val < k := by
            have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
            omega
          rw [vget_vset_ne _ _ (Ne.symm hak), vget_vset_ne _ _ (Ne.symm hak)]
          exact hset a ha_lt
      · rw [hev]
        dsimp only
        by_cases hlt : prev.2.2.1 < hiF ak - loF ak
        · rw [ite_eq_left hlt]
          by_cases hak : a = ak
          · subst hak; exact le_rfl
          · have ha_lt : a.val < k := by
              have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
              omega
            exact (hle a ha_lt).trans hlt.le
        · rw [ite_eq_right hlt]
          by_cases hak : a = ak
          · subst hak; exact le_of_not_gt hlt
          · have ha_lt : a.val < k := by
              have : a.val ≠ k := fun h ↦ hak (Fin.ext h)
              omega
            exact hle a ha_lt
      · rw [hev]
        dsimp only
        by_cases hlt : prev.2.2.1 < hiF ak - loF ak
        · rw [ite_eq_left hlt, ite_eq_left hlt]
        · rw [ite_eq_right hlt, ite_eq_right hlt]; exact heq
  obtain ⟨hset, hle, heq⟩ := hloop d le_rfl
  have heval_eq : (boxBBoxM hd coordM heads tails fallback).eval (RealOp.honest inp) =
      (forFinAux d step d le_rfl init).eval (RealOp.honest inp) := by
    unfold boxBBoxM
    simp only [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, hc_ev, eval_rSub]
    change (forFinM d init step).eval (RealOp.honest inp) = _
    rw [eval_forFinM]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
  · rw [heval_eq]; exact (hset a a.isLt).1
  · rw [heval_eq]; exact (hset a a.isLt).2
  · rw [heval_eq, (hset a a.isLt).1, (hset a a.isLt).2]; exact hle a a.isLt
  · rw [heval_eq]
    set out := (forFinAux d step d le_rfl init).eval (RealOp.honest inp)
    rw [(hset out.2.2.2 out.2.2.2.isLt).1, (hset out.2.2.2 out.2.2.2.isLt).2]
    exact heq
  · unfold boxBBoxM
    simp only [FreeM.countQueries_bind, eval_rOfNat, Nat.cast_zero, cost_rOfNat, hc_ev,
      eval_rSub, cost_rSub]
    have hloop_c := cost_forFinM_le (Q := Q) inp (n := d) (B := 2 * Bc + 2) (init := init)
      (f := step) (fun a st ↦ by
        simp only [step, FreeM.countQueries_bind, cost_rSub, cost_rLt, FreeM.countQueries_pure,
          add_zero]
        have h1 := hcB ((vget heads a).getD fallback) a
        have h2 := hcB ((vget tails a).getD fallback) a
        omega)
    have h0a := hcB ((vget heads a0).getD fallback) a0
    have h0b := hcB ((vget tails a0).getD fallback) a0
    have hloop_c' : (forFinM d init step).countQueries (RealOp.honest inp) ≤ d * (2 * Bc + 3) :=
      hloop_c
    change 1 + ((coordM ((vget heads a0).getD fallback) a0).countQueries (RealOp.honest inp) +
      ((coordM ((vget tails a0).getD fallback) a0).countQueries (RealOp.honest inp) +
      (1 + (forFinM d init step).countQueries (RealOp.honest inp)))) ≤ _
    omega

end BoxPrimitives

/-! ### Volume Packing & Far-Attractor Cone Packing Theorems -/

section PackingBounds

/-- Explicit constant upper bound on `|Near(b)|` in `CoordSpace d E`: `(8 M_L M_U + 4)^d`. -/
@[expose]
def vaidyaNearCap (d ML MU : ℕ) : ℕ :=
  (8 * ML * MU + 4) ^ d

theorem vaidyaNearCap_eq (d ML MU : ℕ) :
    vaidyaNearCap d ML MU = (8 * ML * MU + 4) ^ d := by
  rfl

/-- Explicit constant upper bound on surviving attractors of a popped box `b*` in `CoordSpace d E`:
`(40 M_L M_U + 4)^d + 24^d`. -/
@[expose]
def vaidyaSurvCap (d ML MU : ℕ) : ℕ :=
  (40 * ML * MU + 4) ^ d + 24 ^ d

/-- **Haar Volume Packing Lemma**: any finite collection `S` of pairwise interior-disjoint boxes
`[ulo b, uhi b]` of every side length `≥ W / 2` each containing a subbox `[lo b, hi b]` within
`L_∞`-distance `≤ R · W` of a reference box `[lo₀, hi₀]` of max side `≤ W` has cardinality at
most `(4 R + 4)^d`. -/
theorem vaidya_box_packing_card_le {β : Type*} {d : ℕ} {W R : ℝ}
    (hW : 0 < W) (hR : 0 ≤ R)
    {lo₀ hi₀ : Fin d → ℝ} (h₀ : ∀ a, lo₀ a ≤ hi₀ a ∧ hi₀ a - lo₀ a ≤ W)
    {S : Finset β}
    {lo hi ulo uhi : β → Fin d → ℝ}
    (hside : ∀ b ∈ S, ∀ a, W / 2 ≤ uhi b a - ulo b a)
    (hsub : ∀ b ∈ S, ∀ a, ulo b a ≤ lo b a ∧ lo b a ≤ hi b a ∧ hi b a ≤ uhi b a)
    (hnear : ∀ b ∈ S, boxesDistInf lo₀ hi₀ (lo b) (hi b) ≤ R * W)
    (hdisj : ∀ b₁ ∈ S, ∀ b₂ ∈ S, b₁ ≠ b₂ →
      ∃ a : Fin d, uhi b₁ a ≤ ulo b₂ a ∨ uhi b₂ a ≤ ulo b₁ a) :
    (S.card : ℝ) ≤ (4 * R + 4) ^ d := by
  let q : β → Fin d → ℝ := fun b a ↦
    if hi b a < lo₀ a then hi b a
    else if hi₀ a < lo b a then lo b a
    else max (lo₀ a) (lo b a)
  have hq_mem : ∀ b ∈ S, ∀ a, ulo b a ≤ q b a ∧ q b a ≤ uhi b a := by
    intro b hb a
    obtain ⟨h1, h2, h3⟩ := hsub b hb a
    dsimp only [q]
    split_ifs with hlt1 hlt2
    · exact ⟨h1.trans h2, h3⟩
    · exact ⟨h1, h2.trans h3⟩
    · refine ⟨h1.trans (le_max_right _ _), max_le ?_ (h2.trans h3)⟩
      linarith
  have hq_near : ∀ b ∈ S, ∀ a, lo₀ a - R * W ≤ q b a ∧ q b a ≤ hi₀ a + R * W := by
    intro b hb a
    have hgap : axisGap (lo₀ a) (hi₀ a) (lo b a) (hi b a) ≤ R * W :=
      (axisGap_le_boxesDistInf lo₀ hi₀ (lo b) (hi b) a).trans (hnear b hb)
    have hgap1 : lo₀ a - hi b a ≤ R * W :=
      (le_max_left _ _).trans ((le_max_right 0 _).trans hgap)
    have hgap2 : lo b a - hi₀ a ≤ R * W :=
      (le_max_right _ _).trans ((le_max_right 0 _).trans hgap)
    obtain ⟨h0le, _⟩ := h₀ a
    have hRW : 0 ≤ R * W := mul_nonneg hR hW.le
    dsimp only [q]
    split_ifs with hlt1 hlt2
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [le_max_left (lo₀ a) (lo b a)],
        by linarith [max_le h0le (le_of_not_gt hlt2)]⟩
  let c : β → Fin d → ℝ := fun b a ↦ min (q b a) (uhi b a - W / 2)
  let cube : β → Set (Fin d → ℝ) := fun b ↦ Set.pi Set.univ fun a ↦ Set.Ioo (c b a) (c b a + W / 2)
  let big : Set (Fin d → ℝ) :=
    Set.pi Set.univ fun a ↦ Set.Ioo (lo₀ a - (R + 1 / 2) * W) (lo₀ a + (R + 3 / 2) * W)
  have hcube_sub_ubox : ∀ b ∈ S, ∀ x ∈ cube b, ∀ a, ulo b a < x a ∧ x a < uhi b a := by
    intro b hb x hx a
    have hxa : c b a < x a ∧ x a < c b a + W / 2 := hx a (Set.mem_univ a)
    have hqm := hq_mem b hb a
    have hsd := hside b hb a
    have hca_ge : ulo b a ≤ c b a := le_min hqm.1 (by linarith)
    have hca_le : c b a + W / 2 ≤ uhi b a := by linarith [min_le_right (q b a) (uhi b a - W / 2)]
    exact ⟨lt_of_le_of_lt hca_ge hxa.1, lt_of_lt_of_le hxa.2 hca_le⟩
  have hcube_sub_big : ∀ b ∈ S, cube b ⊆ big := by
    intro b hb x hx a _
    have hxa : c b a < x a ∧ x a < c b a + W / 2 := hx a (Set.mem_univ a)
    have hqn := hq_near b hb a
    have hqm := hq_mem b hb a
    have h0w := (h₀ a).2
    have hca_ge : q b a - W / 2 ≤ c b a := le_min (by linarith) (by linarith)
    have hca_le : c b a ≤ q b a := min_le_left _ _
    exact ⟨by nlinarith, by nlinarith⟩
  have hpair_disj : Set.PairwiseDisjoint (S : Set β) cube := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a, ha | ha⟩ := hdisj b₁ hb₁ b₂ hb₂ hne
    · have h1 := (hcube_sub_ubox b₁ hb₁ x hx₁ a).2
      have h2 := (hcube_sub_ubox b₂ hb₂ x hx₂ a).1
      linarith
    · have h1 := (hcube_sub_ubox b₁ hb₁ x hx₁ a).1
      have h2 := (hcube_sub_ubox b₂ hb₂ x hx₂ a).2
      linarith
  have hmeas_cube : ∀ b ∈ S, MeasurableSet (cube b) := fun b _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_cube : ∀ b, volume (cube b) = ENNReal.ofReal (W / 2) ^ d := by
    intro b
    rw [Real.volume_pi_Ioo]
    simp [Finset.prod_const, Fintype.card_fin]
  have hvol_big : volume big = ENNReal.ofReal ((2 * R + 2) * W) ^ d := by
    rw [Real.volume_pi_Ioo]
    have hdiff : ∀ a : Fin d,
        lo₀ a + (R + 3 / 2) * W - (lo₀ a - (R + 1 / 2) * W) = (2 * R + 2) * W := fun a ↦ by ring
    simp_rw [hdiff]
    simp [Finset.prod_const, Fintype.card_fin]
  have hvol_le : (S.card : ENNReal) * ENNReal.ofReal (W / 2) ^ d ≤
      ENNReal.ofReal ((2 * R + 2) * W) ^ d := by
    calc
      (S.card : ENNReal) * ENNReal.ofReal (W / 2) ^ d
          = ∑ b ∈ S, volume (cube b) := by simp [hvol_cube]
      _ = volume (⋃ b ∈ S, cube b) :=
          (measure_biUnion_finset hpair_disj hmeas_cube).symm
      _ ≤ volume big := measure_mono (Set.iUnion₂_subset hcube_sub_big)
      _ = ENNReal.ofReal ((2 * R + 2) * W) ^ d := hvol_big
  have htoReal := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hpow_pos : 0 < (W / 2) ^ d := pow_pos (by linarith) d
  have hrew : (2 * R + 2) * W = (4 * R + 4) * (W / 2) := by ring
  rw [hrew, mul_pow] at htoReal
  exact le_of_mul_le_mul_right htoReal hpow_pos

/-- **Far-Attractor Cone Packing Lemma**: in any `d`-dimensional `CoordSpace d E` (`1 ≤ d`), any
set `S` of input points at distance `> 10 M_U W` from `x₀` satisfying
`dist (p i) x₀ ≤ nearestNeighborDist p i + 2 M_U W` has cardinality at most `24^d`. -/
theorem vaidya_far_attractors_card_le {n d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} {x₀ : E} {W : ℝ} (hW : 0 < W) {S : Finset (Fin n)}
    (hfar : ∀ i ∈ S, 10 * (CS.MU : ℝ) * W < dist (p i) x₀)
    (hclose : ∀ i ∈ S, dist (p i) x₀ ≤ nearestNeighborDist p i + 2 * (CS.MU : ℝ) * W) :
    S.card ≤ 24 ^ d := by
  classical
  have _ : FiniteDimensional ℝ E := CS.finiteDimensional
  have hdim : Module.finrank ℝ E = d := CS.finrank_eq
  have hcov_lt : Cslib.Metric.coveringNumber (Metric.closedBall (0 : E) 1) (1 / 8) < ⊤ :=
    Cslib.Metric.coveringNumber_lt_top_of_totallyBounded
      (isCompact_closedBall (0 : E) 1).totallyBounded (by norm_num)
  obtain ⟨T, hT_card_eq, hT_cov⟩ := Cslib.Metric.exists_cover_of_coveringNumber_lt_top hcov_lt
  have hT_le : T.card ≤ 24 ^ d := by
    have hbd := Cslib.Metric.coveringNumber_closedBall_toNat_le_three_pow (E := E) (0 : E)
      (R := 1) (ε := 1 / 8) (by norm_num) (by norm_num)
    have hratio : (3 * 1 / (1 / 8) : ℝ) = 24 := by norm_num
    rw [hratio, hdim] at hbd
    have htoNat :
        (Cslib.Metric.coveringNumber (Metric.closedBall (0 : E) 1) (1 / 8)).toNat = T.card := by
      rw [← hT_card_eq]; simp
    rw [htoNat] at hbd
    exact_mod_cast hbd
  have hMU_pos : (0 : ℝ) < (CS.MU : ℝ) := by exact_mod_cast (by have := CS.hMU; omega : 0 < CS.MU)
  have hpos_dist : ∀ i ∈ S, 0 < ‖p i - x₀‖ := fun i hi ↦ by
    have h1 := hfar i hi
    rw [dist_eq_norm] at h1
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) hMU_pos) hW]
  let u : Fin n → E := fun i ↦ (‖p i - x₀‖⁻¹) • (p i - x₀)
  have hu_norm : ∀ i ∈ S, ‖u i‖ = 1 := fun i hi ↦ by
    have hp := hpos_dist i hi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hex_cov : ∀ i ∈ S, ∃ z ∈ T, dist (u i) z ≤ 1 / 8 := fun i hi ↦ by
    have hmem : u i ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu_norm i hi]
    obtain ⟨z, hzT, hdz⟩ := hT_cov (u i) hmem
    exact ⟨z, hzT, Metric.mem_closedBall.mp hdz⟩
  let φ : Fin n → E := fun i ↦ if hi : i ∈ S then Classical.choose (hex_cov i hi) else 0
  have hφ_mem : ∀ i ∈ S, φ i ∈ T ∧ dist (u i) (φ i) ≤ 1 / 8 := fun i hi ↦ by
    simp only [φ, dite_eq_left hi]
    exact Classical.choose_spec (hex_cov i hi)
  have hφ_inj : Set.InjOn φ (S : Set (Fin n)) := by
    intro i hi j hj heq
    by_contra hne
    have hdi := (hφ_mem i hi).2
    have hdj := (hφ_mem j hj).2
    have hu_dist : ‖u j - u i‖ ≤ 1 / 4 := by
      rw [← dist_eq_norm]
      calc
        dist (u j) (u i) ≤ dist (u j) (φ j) + dist (φ j) (u i) := dist_triangle _ _ _
        _ = dist (u j) (φ j) + dist (u i) (φ i) := by rw [← heq, dist_comm (φ i)]
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hdj hdi
        _ = 1 / 4 := by norm_num
    have hstep : ∀ {a b : Fin n}, a ∈ S → b ∈ S → a ≠ b →
        ‖p a - x₀‖ ≤ ‖p b - x₀‖ → ‖u b - u a‖ ≤ 1 / 4 → False := by
      intro a b ha hb hab hle hud
      have hpa := hpos_dist a ha
      have hpb := hpos_dist b hb
      have hdiff : p b - p a = (‖p b - x₀‖ - ‖p a - x₀‖) • u b + ‖p a - x₀‖ • (u b - u a) := by
        have hua : ‖p a - x₀‖ • u a = p a - x₀ := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpa.ne', one_smul]
        have hub : ‖p b - x₀‖ • u b = p b - x₀ := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpb.ne', one_smul]
        rw [smul_sub, sub_smul, sub_add_sub_cancel, hub, hua, sub_sub_sub_cancel_right]
      have hdist_le : dist (p b) (p a) ≤ ‖p b - x₀‖ - (3 / 4) * ‖p a - x₀‖ := by
        rw [dist_eq_norm, hdiff]
        have h1 : ‖(‖p b - x₀‖ - ‖p a - x₀‖) • u b + ‖p a - x₀‖ • (u b - u a)‖ ≤
            ‖(‖p b - x₀‖ - ‖p a - x₀‖) • u b‖ + ‖‖p a - x₀‖ • (u b - u a)‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm b hb, mul_one,
          norm_smul, Real.norm_of_nonneg hpa.le] at h1
        have h2 : ‖p a - x₀‖ * ‖u b - u a‖ ≤ ‖p a - x₀‖ * (1 / 4) :=
          mul_le_mul_of_nonneg_left hud hpa.le
        linarith
      have hnn := nearestNeighborDist_le p hab.symm
      have hfar_a := hfar a ha
      have hcl_b := hclose b hb
      rw [dist_eq_norm] at hfar_a hcl_b
      linarith
    rcases le_total ‖p i - x₀‖ ‖p j - x₀‖ with hle | hle
    · exact hstep hi hj hne hle hu_dist
    · exact hstep hj hi (fun h ↦ hne h.symm) hle (by rwa [norm_sub_rev])
  have hsub_T : S.image φ ⊆ T := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (hφ_mem i hi).1
  calc
    S.card = (S.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
    _ ≤ T.card := Finset.card_le_card hsub_T
    _ ≤ 24 ^ d := hT_le

/-- **Combined Surviving Attractors Bound**: any set `S` of active singletons with pairwise
interior-disjoint unshrunk boxes of side `≥ W / 2` surviving the attractor pruning test against
a popped box `b*` (`dmax = W > 0`, `rep = p k₀ ∈ bbox(b*)`) has size at most
`vaidyaSurvCap d CS.ML CS.MU`. -/
theorem vaidya_surviving_attractors_card_le {n d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {p : Fin n → E} {W : ℝ} (hW : 0 < W)
    {lo₀ hi₀ : Fin d → ℝ} (h₀ : ∀ a, lo₀ a ≤ hi₀ a ∧ hi₀ a - lo₀ a ≤ W)
    {x₀ : E} (hx₀ : ∀ a, lo₀ a ≤ CS.equiv x₀ a ∧ CS.equiv x₀ a ≤ hi₀ a)
    {S : Finset (Fin n)} {ulo uhi : Fin n → Fin d → ℝ}
    (hside : ∀ i ∈ S, ∀ a, W / 2 ≤ uhi i a - ulo i a)
    (hmem : ∀ i ∈ S, ∀ a, ulo i a ≤ CS.equiv (p i) a ∧ CS.equiv (p i) a ≤ uhi i a)
    (hdisj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ →
      ∃ a : Fin d, uhi i₁ a ≤ ulo i₂ a ∨ uhi i₂ a ≤ ulo i₁ a)
    (hsurv : ∀ i ∈ S, dist (p i) x₀ ≤ nearestNeighborDist p i + 2 * (CS.MU : ℝ) * W) :
    S.card ≤ vaidyaSurvCap d CS.ML CS.MU := by
  classical
  let Sclose := S.filter fun i ↦ dist (p i) x₀ ≤ 10 * (CS.MU : ℝ) * W
  let Sfar := S.filter fun i ↦ ¬ (dist (p i) x₀ ≤ 10 * (CS.MU : ℝ) * W)
  have hpart : S.card = Sclose.card + Sfar.card := by
    simpa [Sclose, Sfar] using (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun i ↦ dist (p i) x₀ ≤ 10 * (CS.MU : ℝ) * W)).symm
  have hclose_card : Sclose.card ≤ (40 * CS.ML * CS.MU + 4) ^ d := by
    have hreal := vaidya_box_packing_card_le (β := Fin n) (d := d) (W := W)
      (R := 10 * (CS.ML : ℝ) * (CS.MU : ℝ)) hW (by positivity) h₀ (S := Sclose)
      (lo := fun i a ↦ CS.equiv (p i) a) (hi := fun i a ↦ CS.equiv (p i) a)
      (ulo := ulo) (uhi := uhi)
      (fun i hi ↦ hside i (Finset.mem_filter.mp hi).1)
      (fun i hi a ↦ ⟨(hmem i (Finset.mem_filter.mp hi).1 a).1, le_rfl,
        (hmem i (Finset.mem_filter.mp hi).1 a).2⟩)
      (fun i hi ↦ by
        have hdi : dist (p i) x₀ ≤ 10 * (CS.MU : ℝ) * W := (Finset.mem_filter.mp hi).2
        have hbd := boxesDistInf_le_ML_mul_dist CS hx₀ (fun a ↦ ⟨le_rfl, le_rfl⟩) (y := p i)
        rw [dist_comm] at hbd
        have hML_nn : (0 : ℝ) ≤ (CS.ML : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hdi hML_nn
        linarith)
      (fun i₁ h₁ i₂ h₂ hne ↦
        hdisj i₁ (Finset.mem_filter.mp h₁).1 i₂ (Finset.mem_filter.mp h₂).1 hne)
    have hcast : ((40 * CS.ML * CS.MU + 4) ^ d : ℝ) =
        (4 * (10 * (CS.ML : ℝ) * (CS.MU : ℝ)) + 4) ^ d := by
      congr 1; ring
    rw [← hcast] at hreal
    exact_mod_cast hreal
  have hfar_card : Sfar.card ≤ 24 ^ d :=
    vaidya_far_attractors_card_le CS hW (S := Sfar)
      (fun i hi ↦ lt_of_not_ge (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ hsurv i (Finset.mem_filter.mp hi).1)
  unfold vaidyaSurvCap
  omega

end PackingBounds

end Papers.arxiv_1607_02184
