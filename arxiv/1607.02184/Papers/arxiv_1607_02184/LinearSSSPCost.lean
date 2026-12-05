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

public import Papers.arxiv_1607_02184.LinearSSSPCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear `O(N + n)` Amortized Cost Analysis of HKRS Multi-Level Dijkstra

Combines the HKRS charging lemmas and degree-`≤ 3` cut-tail bounds (`LinearSSSPCharge.lean`)
with multi-scale geometric unrolling across scales `r_m` to prove the unconditional linear-time
Real-RAM query bound `hkrsSSSPM_cost`.

## Main definitions

* `hkrsRunConst`: explicit linear-time constant depending only on `(P, C_div, C_reg)`.

## Main results

* `hkrsSSSPM_cost`: `O(N + n)` Real-RAM query bound for `hkrsSSSPM` with `topFuel = N + 1`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

section LinearTimeBound

/-- Explicit linear-time constant for `hkrsSSSPM_cost` depending only on `(P, C_div, C_reg)`. -/
noncomputable def hkrsRunConst (P : SepParams) (C_div : ℝ) (C_reg : ℕ) : ℝ :=
  let Cd := max 0 C_div
  let G1 := (1 - (2 : ℝ) ^ (-(hkrsDelta P)))⁻¹
  let G2 := (1 - (2 : ℝ) ^ (-(2 * hkrsDelta P)))⁻¹
  let G3 := (1 - (2 : ℝ) ^ (-(3 * hkrsDelta P)))⁻¹
  let G5 := (1 - (2 : ℝ) ^ (-(5 * hkrsDelta P)))⁻¹
  let G6 := (1 - (2 : ℝ) ^ (-(6 * hkrsDelta P)))⁻¹
  let H0 := hkrsHeapOpCost P C_reg 0
  let HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
  let CO := 7 * Cd * G3
  let Cemp := 7 * Cd + 2 * CO
  let CE := 1 + CO + Cemp * G3 + Cemp
  hkrsInitConst P C_div C_reg +
    H0 * (3 * CE + 3 * (1 + CO) + 1) +
    HC * (3 * CE * G1 + 1) +
    3 * (2 + H0) * (1 + CO) +
    3 * HC * (4 * Cd * G6 + 7 * Cd * G2 + 2 * CO * G2 + 8 * (1 + 3 * (C_reg : ℝ)) * Cd * G5)


/-- Part 2: Global `E_m` call-count bounds and the heap-operations sum in `cost_telescope`. -/
private theorem hkrs_heap_sum_bound {N : ℕ} {g : AdjDigraph ℝ N}
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {isSource : Vector Bool N} {topLimit : ℕ}
    (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (hX_global : ∀ m (_ : 1 ≤ m) (hmK : m < H.K),
      hkrsX g isSource hV.numRegions_zero rootCall m ≤
        7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
          hkrsO g isSource hV.numRegions_zero rootCall m)
    (hO_bound : ∀ m (_ : m < H.K),
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        7 * max 0 C_div * (1 - (2 : ℝ) ^ (-(3 * hkrsDelta P)))⁻¹ * (n : ℝ) *
          ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * hkrsDelta P))⁻¹)
    (hE0_le : (hkrsE rootCall 0 : ℝ) ≤
      (N : ℝ) + 7 * max 0 C_div * (1 - (2 : ℝ) ^ (-(3 * hkrsDelta P)))⁻¹ * (n : ℝ)) :
    let Cd := max 0 C_div
    let δ := hkrsDelta P
    let G1 := (1 - (2 : ℝ) ^ (-δ))⁻¹
    let G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
    let H0 := hkrsHeapOpCost P C_reg 0
    let HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
    let CO := 7 * Cd * G3
    let Cemp := 7 * Cd + 2 * CO
    let CE := 1 + CO + Cemp * G3 + Cemp
    ∑ j ∈ Finset.range H.K,
      (if hj : j + 1 ≤ H.K then
        hkrsHeapOpCost P C_reg j *
          (((rootCall.callsAtLevel (j + 1) hj).length : ℝ) +
            2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
      else 0) ≤
    (H0 * (3 * CE + 3 * (1 + CO) + 1) + HC * (3 * CE * G1 + 1)) *
      ((N : ℝ) + (n : ℝ) + 1) := by
  classical
  set Cd := max 0 C_div
  set δ := hkrsDelta P
  have hδ : 0 < δ := hkrsDelta_pos P
  have hgeom_pos : ∀ c : ℝ, 0 < c → 0 < (1 - (2 : ℝ) ^ (-c))⁻¹ := hkrsGeom_pos
  set G1 := (1 - (2 : ℝ) ^ (-δ))⁻¹
  set G2 := (1 - (2 : ℝ) ^ (-(2 * δ)))⁻¹
  set G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
  set G5 := (1 - (2 : ℝ) ^ (-(5 * δ)))⁻¹
  set G6 := (1 - (2 : ℝ) ^ (-(6 * δ)))⁻¹
  have hG1 : 0 < G1 := hkrsGeom_pos δ hδ
  have hG2 : 0 < G2 := hkrsGeom_pos (2 * δ) (by linarith)
  have hG3 : 0 < G3 := hkrsGeom_pos (3 * δ) (by linarith)
  have hG5 : 0 < G5 := hkrsGeom_pos (5 * δ) (by linarith)
  have hG6 : 0 < G6 := hkrsGeom_pos (6 * δ) (by linarith)
  set H0 := hkrsHeapOpCost P C_reg 0
  set HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
  set CO := 7 * Cd * G3
  set Cemp := 7 * Cd + 2 * CO
  set CE := 1 + CO + Cemp * G3 + Cemp
  have hCd_nn : 0 ≤ Cd := le_max_left _ _
  have hH0_pos : 0 < H0 := hkrsHeapOpCost_pos P C_reg 0
  have hHC_pos : 0 < HC := by positivity
  have hCO_nn : 0 ≤ CO := by positivity
  have hCemp_nn : 0 ≤ Cemp := by positivity
  have hCE_pos : 1 ≤ CE := by
    have : 0 ≤ CO + Cemp * G3 + Cemp := by positivity
    linarith
  have hr_ge16 : ∀ m, 1 ≤ m → (16 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm)
    exact_mod_cast this
  have hr_pos : ∀ m, 1 ≤ m → (0 : ℝ) < (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hr_ge1 : ∀ m, 1 ≤ m → (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hnum_le : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) ≤
        Cd * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c) := hkrsNumRegions_le hV
  let Emp_cnt (m : ℕ) : ℕ :=
    if hmK : m < H.K then
      match m with
      | 0 => 0
      | m' + 1 =>
        (rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
          decide (c.children.length < H.alpha ⟨m' + 1, hmK⟩)
    else 0
  have hEmp_le_OX : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K), Emp_cnt m ≤
    hkrsO g isSource hV.numRegions_zero rootCall m +
      hkrsX g isSource hV.numRegions_zero rootCall m := by
    intro m hm1 hmK
    cases m with
    | zero => omega
    | succ m' =>
      rw [hkrsO_eq g isSource hV.numRegions_zero rootCall hmK.le,
        hkrsX_eq g isSource hV.numRegions_zero rootCall hmK.le]
      simp only [Emp_cnt, dite_eq_left hmK]
      obtain ⟨hvalM, _⟩ := HKRSCall.Valid.callsAtLevel_chain rootCall hroot (m' + 1) hmK.le
      have hdisj : ∀ c : HKRSCall H (m' + 1) hmK.le,
          decide (OverStart g isSource H hV.numRegions_zero c) = true →
          decide (Cross g isSource H hV.numRegions_zero c) = false := by
        intro c h1; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
        exact fun h2 ↦ h2.1 h1
      rw [← list_countP_disjoint_or _ _ hdisj]
      have hmono : ∀ (L : List (HKRSCall H (m' + 1) hmK.le)),
          (∀ c ∈ L, c.Valid g isSource P n C_div C_reg hV (H.alpha ⟨m' + 1, hmK⟩)) →
          L.countP (fun c ↦ decide (c.children.length < H.alpha ⟨m' + 1, hmK⟩)) ≤
            L.countP (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c) ||
              decide (Cross g isSource H hV.numRegions_zero c)) := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons u rest ih =>
          intro hvs
          have hvu := hvs u (List.mem_cons_self ..)
          have hih := ih (fun c hc ↦ hvs c (List.mem_cons_of_mem _ hc))
          rw [List.countP_cons, List.countP_cons]
          by_cases hlt : u.children.length < H.alpha ⟨m' + 1, hmK⟩
          · rw [decide_eq_true hlt]
            have hend : EndBad g isSource H hV.numRegions_zero u :=
              Or.inr (hvu.2.2.2.1 hlt)
            by_cases ho : OverStart g isSource H hV.numRegions_zero u
            · simp [ho]; omega
            · have hcr : Cross g isSource H hV.numRegions_zero u := ⟨ho, hend⟩
              simp [ho, hcr]; omega
          · rw [decide_eq_false hlt]; cases (_ || _) <;> simp <;> omega
      exact hmono _ (fun c hc ↦ by simpa [hmK] using (hvalM c hc).1)
  have hEmp_bound : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (Emp_cnt m : ℝ) ≤ Cemp * (n : ℝ) * ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ := by
    intro m hm1 hmK
    have h1 : (Emp_cnt m : ℝ) ≤
        7 * (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) +
          2 * (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) := by
      have hA := hEmp_le_OX m hm1 hmK
      have hB := hX_global m hm1 hmK
      exact_mod_cast (by omega : Emp_cnt m ≤ 7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
        2 * hkrsO g isSource hV.numRegions_zero rootCall m)
    have hnum := hnum_le m hm1 hmK
    have hrp := hr_pos m hm1
    have hpow_le : ((hkrsRSeq P m : ℝ) ^ (1 - P.c))⁻¹ ≤ ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ := by
      apply inv_anti₀ (Real.rpow_pos_of_pos hrp _)
      apply Real.rpow_le_rpow_of_exponent_le (hr_ge1 m hm1)
      dsimp [δ]; rw [hkrsDelta_eq]; linarith [P.hc1]
    have hnum3 : (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) ≤
        Cd * (n : ℝ) * ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ := by
      rw [div_eq_mul_inv] at hnum
      exact hnum.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have hOm := hO_bound m hmK
    have hrm_mono : ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * δ))⁻¹ ≤ ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ := by
      apply inv_anti₀ (Real.rpow_pos_of_pos hrp _)
      apply Real.rpow_le_rpow hrp.le
      · exact_mod_cast hkrsRSeq_mono P (Nat.le_succ m)
      · linarith
    have hOm3 : (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
      CO * (n : ℝ) * ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ :=
      hOm.trans (mul_le_mul_of_nonneg_left hrm_mono (by positivity))
    dsimp only [Cemp]
    linarith
  -- Step inequality `hkrsE rootCall m ≤ hkrsE rootCall (m - 1) / α_m + Emp_cnt m` for `1 ≤ m <
  -- H.K`.
  have hE_step : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (hkrsE rootCall m : ℝ) ≤
        (hkrsE rootCall (m - 1) : ℝ) / (hkrsAlphaSeq P m : ℝ) + (Emp_cnt m : ℝ) := by
    intro m hm1 hmK
    cases m with
    | zero => omega
    | succ m' =>
      have hfull_mul :
          ((rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
              decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩)) * hkrsAlphaSeq P (m' + 1) ≤
          (rootCall.callsAtLevel m' (by omega)).length := by
        rw [rootCall.callsAtLevel_step hmK.le, List.length_flatten]
        have hlist : ∀ (L : List (HKRSCall H (m' + 1) hmK.le)),
            (L.countP fun c ↦ decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩)) *
              hkrsAlphaSeq P (m' + 1) ≤ (L.map (fun c ↦ c.children.length)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons u rest ih =>
            simp only [List.countP_cons, List.map_cons, List.sum_cons]
            by_cases hfull : ¬ u.children.length < H.alpha ⟨m' + 1, hmK⟩
            · rw [decide_eq_true hfull]; simp only [ite_true]
              rw [hV.alpha_eq ⟨m' + 1, hmK⟩] at hfull
              dsimp only at hfull
              have hge : hkrsAlphaSeq P (m' + 1) ≤ u.children.length := by omega
              nlinarith
            · rw [decide_eq_false hfull]; simp only [Bool.false_eq_true, ite_false, add_zero]; omega
        rw [List.map_map]
        exact hlist (rootCall.callsAtLevel (m' + 1) hmK.le)
      have htot_split : (rootCall.callsAtLevel (m' + 1) hmK.le).length =
          ((rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
            decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩)) +
          ((rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
            decide (c.children.length < H.alpha ⟨m' + 1, hmK⟩)) := by
        have hdisj : ∀ c : HKRSCall H (m' + 1) hmK.le,
            decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩) = true →
            decide (c.children.length < H.alpha ⟨m' + 1, hmK⟩) = false := by
          intro c h1; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢; exact h1
        rw [← list_countP_disjoint_or _ _ hdisj]
        have hallT : (fun c : HKRSCall H (m' + 1) hmK.le ↦
            decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩) ||
            decide (c.children.length < H.alpha ⟨m' + 1, hmK⟩)) = fun _ ↦ true := by
          funext c; by_cases h : c.children.length < H.alpha ⟨m' + 1, hmK⟩ <;> simp [h]
        rw [hallT, List.countP_true]
      have hα_pos : (0 : ℝ) < (hkrsAlphaSeq P (m' + 1) : ℝ) := by
        have := hkrsAlphaSeq_pos P (m' + 1); exact_mod_cast (by omega : 0 < hkrsAlphaSeq P (m' + 1))
      have hfull_R : (((rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
            decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩)) : ℝ) ≤
          (hkrsE rootCall m' : ℝ) / (hkrsAlphaSeq P (m' + 1) : ℝ) := by
        rw [le_div_iff₀ hα_pos, hkrsE_eq rootCall (show m' ≤ H.K by omega)]
        exact_mod_cast hfull_mul
      have hsplit_R : (hkrsE rootCall (m' + 1) : ℝ) =
          (((rootCall.callsAtLevel (m' + 1) hmK.le).countP fun c ↦
            decide (¬ c.children.length < H.alpha ⟨m' + 1, hmK⟩)) : ℝ) + (Emp_cnt (m' +
              1) : ℝ) := by
        rw [hkrsE_eq rootCall hmK.le]
        simp only [Emp_cnt, dite_eq_left hmK]
        exact_mod_cast htot_split
      change (hkrsE rootCall (m' + 1) : ℝ) ≤
        (hkrsE rootCall m' : ℝ) / (hkrsAlphaSeq P (m' + 1) : ℝ) +
        (Emp_cnt (m' + 1) : ℝ)
      linarith
  -- Unroll `hkrsE rootCall m ≤ (hkrsE rootCall 0 + ∑_{j=1}^{m-1} Emp_cnt j) / α_m + Emp_cnt m`.
  have hE_unroll : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (hkrsE rootCall m : ℝ) ≤
        ((hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 (m - 1), (Emp_cnt j : ℝ)) /
          (hkrsAlphaSeq P m : ℝ) + (Emp_cnt m : ℝ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hm1 hmK
      cases m with
      | zero =>
        have h1 := hE_step 1 le_rfl hmK
        simpa using h1
      | succ m' =>
        have hprev := ih (by omega) (by omega)
        have hcur := hE_step (m' + 2) (by omega) hmK
        have hα1 : (1 : ℝ) ≤ (hkrsAlphaSeq P (m' + 1) : ℝ) := by
          exact_mod_cast hkrsAlphaSeq_pos P (m' + 1)
        have hα2_pos : (0 : ℝ) < (hkrsAlphaSeq P (m' + 2) : ℝ) := by
          have := hkrsAlphaSeq_pos P (m' + 2)
          exact_mod_cast (by omega : 0 < hkrsAlphaSeq P (m' + 2))
        have hnum_nn : 0 ≤ (hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 m', (Emp_cnt j : ℝ) := by
          positivity
        have hdiv1 : ((hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 m', (Emp_cnt j : ℝ)) /
              (hkrsAlphaSeq P (m' + 1) : ℝ) ≤
            (hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 m', (Emp_cnt j : ℝ) :=
          div_le_self hnum_nn hα1
        have hIcc : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hprev' : (hkrsE rootCall (m' + 1) : ℝ) ≤
            ((hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 m', (Emp_cnt j : ℝ)) /
              (hkrsAlphaSeq P (m' + 1) : ℝ) + (Emp_cnt (m' + 1) : ℝ) := hprev
        have hE_le : (hkrsE rootCall (m' + 1) : ℝ) ≤
            (hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 (m' + 1), (Emp_cnt j : ℝ) := by
          rw [hIcc, Finset.sum_insert (by simp)]
          linarith
        have hdiv2 := div_le_div_of_nonneg_right hE_le hα2_pos.le
        have hcur' : (hkrsE rootCall (m' + 2) : ℝ) ≤
            (hkrsE rootCall (m' + 1) : ℝ) / (hkrsAlphaSeq P (m' + 2) : ℝ) + (Emp_cnt (m' +
              2) : ℝ) := hcur
        change (hkrsE rootCall (m' + 2) : ℝ) ≤
          ((hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 (m' + 1), (Emp_cnt j : ℝ)) /
            (hkrsAlphaSeq P (m' + 2) : ℝ) + (Emp_cnt (m' + 2) : ℝ)
        linarith
  -- Closed-form bound `hkrsE rootCall m ≤ CE * (N + n) / r_m^{2δ}` for `1 ≤ m < H.K`.
  have hE_bound : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (hkrsE rootCall m : ℝ) ≤ CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P m : ℝ) ^ (2 * δ))⁻¹ := by
    intro m hm1 hmK
    have hsum_emp : ∑ j ∈ Finset.Icc 1 (m - 1), (Emp_cnt j : ℝ) ≤ Cemp * G3 * (n : ℝ) := by
      have hinv1 : ((hkrsRSeq P 1 : ℝ) ^ (3 * δ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_rpow (hr_ge1 1 le_rfl) (by linarith))
      calc
        ∑ j ∈ Finset.Icc 1 (m - 1), (Emp_cnt j : ℝ)
            ≤ ∑ j ∈ Finset.Icc 1 (m - 1), Cemp * (n : ℝ) * ((hkrsRSeq P j : ℝ) ^ (3 * δ))⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_Icc] at hj; exact hEmp_bound j hj.1 (by omega)
        _ = Cemp * (n : ℝ) * ∑ j ∈ Finset.Icc 1 (m - 1), ((hkrsRSeq P j : ℝ) ^ (3 * δ))⁻¹ := by
          rw [← Finset.mul_sum]
        _ ≤ Cemp * (n : ℝ) * (G3 * ((hkrsRSeq P 1 : ℝ) ^ (3 * δ))⁻¹) :=
          mul_le_mul_of_nonneg_left (hkrsGeomSum_le P (by linarith) le_rfl (m - 1)) (by positivity)
        _ ≤ Cemp * (n : ℝ) * (G3 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv1 hG3.le) (by positivity)
        _ = Cemp * G3 * (n : ℝ) := by ring
    have hα_ge := hkrsAlphaSeq_ge_rpow P hm1
    have hrp := hr_pos m hm1
    have hpow2_pos : 0 < (hkrsRSeq P m : ℝ) ^ (2 * δ) := Real.rpow_pos_of_pos hrp _
    have hinv_α : ((hkrsAlphaSeq P m : ℝ))⁻¹ ≤ ((hkrsRSeq P m : ℝ) ^ (2 * δ))⁻¹ :=
      inv_anti₀ hpow2_pos hα_ge
    have hpow3_le : ((hkrsRSeq P m : ℝ) ^ (3 * δ))⁻¹ ≤ ((hkrsRSeq P m : ℝ) ^ (2 * δ))⁻¹ :=
      inv_anti₀ hpow2_pos (Real.rpow_le_rpow_of_exponent_le (hr_ge1 m hm1) (by linarith))
    have hnum_le' : (hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 (m - 1), (Emp_cnt j : ℝ) ≤
        (1 + CO + Cemp * G3) * ((N : ℝ) + (n : ℝ)) := by
      have h0 : 0 ≤ (CO + Cemp * G3) * (N : ℝ) := by positivity
      linarith
    have h1 := hE_unroll m hm1 hmK
    have h2 : ((hkrsE rootCall 0 : ℝ) + ∑ j ∈ Finset.Icc 1 (m - 1), (Emp_cnt j : ℝ)) /
          (hkrsAlphaSeq P m : ℝ) ≤
        (1 + CO + Cemp * G3) * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P m : ℝ) ^ (2 * δ))⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right hnum_le' (by positivity)).trans
        (mul_le_mul_of_nonneg_left hinv_α (by positivity))
    have h3 : (Emp_cnt m : ℝ) ≤ Cemp * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P m : ℝ) ^ (2 * δ))⁻¹ := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hstep := (hEmp_bound m hm1 hmK).trans
        (mul_le_mul_of_nonneg_left hpow3_le (by positivity))
      have hmn : Cemp * (n : ℝ) ≤ Cemp * ((N : ℝ) + (n : ℝ)) := by nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_right hmn (by positivity))
    dsimp only [CE]
    linarith
  -- Step 4: Bound the heap-operations sum in `cost_telescope`.
  have hheap_sum :
      ∑ j ∈ Finset.range H.K,
        (if hj : j + 1 ≤ H.K then
          hkrsHeapOpCost P C_reg j *
            (((rootCall.callsAtLevel (j + 1) hj).length : ℝ) +
              2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
        else 0) ≤
      (H0 * (3 * CE + 3 * (1 + CO) + 1) + HC * (3 * CE * G1 + 1)) *
        ((N : ℝ) + (n : ℝ) + 1) := by
    have hsplit_range : Finset.range H.K = insert 0 (Finset.Icc 1 (H.K - 1)) := by
      have := H.hK; ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit_range, Finset.sum_insert (by simp)]
    have hK1 : 1 ≤ H.K := H.hK
    rw [dite_eq_left hK1]
    -- `j = 0` term:
    have hj0_le : H0 * (((rootCall.callsAtLevel 1 hK1).length : ℝ) +
          2 * ((rootCall.callsAtLevel 0 (Nat.zero_le _)).length : ℝ)) ≤
        H0 * (3 * CE + 3 * (1 + CO) + 1) * ((N : ℝ) + (n : ℝ) + 1) := by
      have hE1_le : ((rootCall.callsAtLevel 1 hK1).length : ℝ) ≤
          CE * ((N : ℝ) + (n : ℝ)) + 1 := by
        by_cases hKgt1 : 1 < H.K
        · have h1 := hE_bound 1 le_rfl hKgt1
          rw [hkrsE_eq rootCall hK1] at h1
          have hinv1 : ((hkrsRSeq P 1 : ℝ) ^ (2 * δ))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (Real.one_le_rpow (hr_ge1 1 le_rfl) (by linarith))
          have h2 : CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P 1 : ℝ) ^ (2 * δ))⁻¹ ≤
              CE * ((N : ℝ) + (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
          linarith
        · have hKeq1 : H.K = 1 := by omega
          have hlen1 : (rootCall.callsAtLevel 1 hK1).length = 1 :=
            callsAtLevel_length_of_eq hKeq1.symm hK1 rootCall
          rw [hlen1, Nat.cast_one]
          have : 0 ≤ CE * ((N : ℝ) + (n : ℝ)) := by positivity
          linarith
      have hE0' : ((rootCall.callsAtLevel 0 (Nat.zero_le _)).length : ℝ) ≤
          (1 + CO) * ((N : ℝ) + (n : ℝ)) := by
        rw [hkrsE_eq rootCall (Nat.zero_le H.K)] at hE0_le
        have h1 : 0 ≤ CO * (N : ℝ) := by positivity
        have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith
      have hsum : ((rootCall.callsAtLevel 1 hK1).length : ℝ) +
            2 * ((rootCall.callsAtLevel 0 (Nat.zero_le _)).length : ℝ) ≤
          (3 * CE + 3 * (1 + CO) + 1) * ((N : ℝ) + (n : ℝ) + 1) := by
        have h1 : 0 ≤ CE * ((N : ℝ) + (n : ℝ)) := by positivity
        have h2 : 0 ≤ (1 + CO) * ((N : ℝ) + (n : ℝ)) := by positivity
        have h3 : 0 ≤ 3 * CE + 3 * (1 + CO) := by positivity
        have h4 : 0 ≤ (N : ℝ) + (n : ℝ) := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hH0_pos.le
      linarith
    -- `1 ≤ j ≤ H.K - 1` terms:
    have hmid_le : ∑ j ∈ Finset.Icc 1 (H.K - 1),
          (if hj : j + 1 ≤ H.K then
            hkrsHeapOpCost P C_reg j *
              (((rootCall.callsAtLevel (j + 1) hj).length : ℝ) +
                2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
          else 0) ≤
        HC * (3 * CE * G1 + 1) * ((N : ℝ) + (n : ℝ) + 1) := by
      -- Split each term: `2 * hkrsE rootCall j` and `hkrsE rootCall (j + 1)` (separating `j = H.K -
      -- 1` where
      -- `hkrsE rootCall H.K = 1` and `r_{H.K - 1}^δ ≤ r_{H.K - 1} < n`).
      have hper_j : ∀ j ∈ Finset.Icc 1 (H.K - 1),
          (if hj : j + 1 ≤ H.K then
            hkrsHeapOpCost P C_reg j *
              (((rootCall.callsAtLevel (j + 1) hj).length : ℝ) +
                2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
          else 0) ≤
          HC * (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ δ)⁻¹) +
          if j = H.K - 1 then HC * (n : ℝ) else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjK : j + 1 ≤ H.K := by omega
        rw [dite_eq_left hjK, hkrsHeapOpCost_pos_level P C_reg hj.1]
        have hrp := hr_pos j hj.1
        have hpow_mul : (hkrsRSeq P j : ℝ) ^ δ * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ =
            ((hkrsRSeq P j : ℝ) ^ δ)⁻¹ := by
          have h2 : 2 * δ = δ + δ := by ring
          rw [h2, Real.rpow_add hrp, mul_inv]
          have hne : (hkrsRSeq P j : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hrp _).ne'
          field_simp [hne]
        have hEj := hE_bound j hj.1 (by omega)
        rw [hkrsE_eq rootCall (Nat.le_of_succ_le hjK)] at hEj
        by_cases hlast : j = H.K - 1
        · rw [ite_eq_left hlast]
          have htop_len : (rootCall.callsAtLevel (j + 1) hjK).length = 1 :=
            callsAtLevel_length_of_eq (by omega) hjK rootCall
          rw [htop_len, Nat.cast_one]
          have hr_lt_n : (hkrsRSeq P j : ℝ) ^ δ ≤ (n : ℝ) := by
            have h1 : (hkrsRSeq P j : ℝ) ^ δ ≤ (hkrsRSeq P j : ℝ) := by
              have hδ1 : δ ≤ (1 : ℝ) := by dsimp only [δ]; linarith [hkrsDelta_lt_seventh P]
              simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (hr_ge1 j hj.1) hδ1
            have h2 := hV.rSeq_mid_lt j hj.1 (by omega)
            rw [hV.rSeq_eq] at h2; dsimp only at h2
            have h2R : (hkrsRSeq P j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2.le
            exact h1.trans h2R
          have hterm1 : HC * (hkrsRSeq P j : ℝ) ^ δ * 1 ≤ HC * (n : ℝ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hr_lt_n hHC_pos.le
          have hterm2 : HC * (hkrsRSeq P j : ℝ) ^ δ *
                (2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hjK)).length : ℝ)) ≤
              HC * (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ δ)⁻¹) := by
            have hstep : 2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hjK)).length : ℝ) ≤
                3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ := by
              have hnn : 0 ≤ CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ := by
                positivity
              linarith
            calc
              HC * (hkrsRSeq P j : ℝ) ^ δ *
                  (2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hjK)).length : ℝ))
                  ≤ HC * (hkrsRSeq P j : ℝ) ^ δ *
                      (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
              _ = HC * (3 * CE * ((N : ℝ) + (n : ℝ)) *
                    ((hkrsRSeq P j : ℝ) ^ δ * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹)) := by ring
              _ = HC * (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ δ)⁻¹) := by
                rw [hpow_mul]
          dsimp only [HC] at hterm1 hterm2 ⊢
          linarith
        · rw [ite_eq_right hlast, add_zero]
          have hj1K : j + 1 < H.K := by omega
          have hEj1 := hE_bound (j + 1) (by omega) hj1K
          rw [hkrsE_eq rootCall hjK] at hEj1
          have hmono : ((hkrsRSeq P (j + 1) : ℝ) ^ (2 * δ))⁻¹ ≤
              ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hrp _)
              (Real.rpow_le_rpow hrp.le (by exact_mod_cast hkrsRSeq_mono P (Nat.le_succ j))
                (by linarith))
          have hEj1' : ((rootCall.callsAtLevel (j + 1) hjK).length : ℝ) ≤
              CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ :=
            hEj1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
          have hcomb : ((rootCall.callsAtLevel (j + 1) hjK).length : ℝ) +
                2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hjK)).length : ℝ) ≤
              3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ := by linarith
          calc
            HC * (hkrsRSeq P j : ℝ) ^ δ *
                (((rootCall.callsAtLevel (j + 1) hjK).length : ℝ) +
                  2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hjK)).length : ℝ))
                ≤ HC * (hkrsRSeq P j : ℝ) ^ δ *
                    (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
            _ = HC * (3 * CE * ((N : ℝ) + (n : ℝ)) *
                  ((hkrsRSeq P j : ℝ) ^ δ * ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹)) := by ring
            _ = HC * (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ δ)⁻¹) := by
              rw [hpow_mul]
      have hsum_last : ∑ j ∈ Finset.Icc 1 (H.K - 1), (if j = H.K - 1 then HC * (n : ℝ) else 0) ≤
          HC * (n : ℝ) := by
        by_cases hmem : H.K - 1 ∈ Finset.Icc 1 (H.K - 1)
        · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ HC * (n : ℝ)), ite_eq_left hmem]
        · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ HC * (n : ℝ)), ite_eq_right hmem]; positivity
      have hinv1 : ((hkrsRSeq P 1 : ℝ) ^ δ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_rpow (hr_ge1 1 le_rfl) hδ.le)
      have hsum_main : ∑ j ∈ Finset.Icc 1 (H.K - 1),
            HC * (3 * CE * ((N : ℝ) + (n : ℝ)) * ((hkrsRSeq P j : ℝ) ^ δ)⁻¹) ≤
          HC * (3 * CE * G1) * ((N : ℝ) + (n : ℝ)) := by
        calc
          _ = HC * (3 * CE * ((N : ℝ) + (n : ℝ))) *
                ∑ j ∈ Finset.Icc 1 (H.K - 1), ((hkrsRSeq P j : ℝ) ^ δ)⁻¹ := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ ≤ HC * (3 * CE * ((N : ℝ) + (n : ℝ))) * (G1 * ((hkrsRSeq P 1 : ℝ) ^ δ)⁻¹) :=
            mul_le_mul_of_nonneg_left (hkrsGeomSum_le P hδ le_rfl (H.K - 1)) (by positivity)
          _ ≤ HC * (3 * CE * ((N : ℝ) + (n : ℝ))) * (G1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv1 hG1.le) (by positivity)
          _ = HC * (3 * CE * G1) * ((N : ℝ) + (n : ℝ)) := by ring
      have htot : (∑ j ∈ Finset.Icc 1 (H.K - 1),
          if hj : j + 1 ≤ H.K then
            hkrsHeapOpCost P C_reg j *
              (((rootCall.callsAtLevel (j + 1) hj).length : ℝ) +
                2 * ((rootCall.callsAtLevel j (Nat.le_of_succ_le hj)).length : ℝ))
          else 0) ≤
          HC * (3 * CE * G1) * ((N : ℝ) + (n : ℝ)) + HC * (n : ℝ) :=
        (Finset.sum_le_sum hper_j).trans (by
          rw [Finset.sum_add_distrib]
          exact add_le_add hsum_main hsum_last)
      have h1 : 0 ≤ HC * (3 * CE * G1) := by positivity
      have h2 : 0 ≤ HC * ((N : ℝ) + 1) := by positivity
      linarith
    linarith
  exact hheap_sum

/-- Part 3: Cut-edge `OverStart` propagation bound `OCut(ℓ, 0)` for a fixed cut level `ℓ`. -/
private theorem hkrs_cut_over_bound {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    (hin : ∀ y, g.inDeg y ≤ 3)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {isSource : Vector Bool N} {topLimit : ℕ}
    (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (hX_global : ∀ m (_ : 1 ≤ m) (hmK : m < H.K),
      hkrsX g isSource hV.numRegions_zero rootCall m ≤
        7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
          hkrsO g isSource hV.numRegions_zero rootCall m)
    (ℓ : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ < H.K)
    [DecidablePred fun c : HKRSCall H 0 (Nat.zero_le _) ↦
      OverStart g isSource H hV.numRegions_zero c] :
    (((rootCall.callsAtLevel 0 (Nat.zero_le _)).countP fun c ↦
        decide (Fin.cast hV.numRegions_zero c.reg ∈ CutVert g H hV.numRegions_zero ℓ hℓK.le ∧
          OverStart g isSource H hV.numRegions_zero c)) : ℝ) ≤
      (hkrsRSeq P ℓ : ℝ) ^ (4 * hkrsDelta P) *
        (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
          2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) +
      8 * (1 + 3 * (C_reg : ℝ)) * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
        (hkrsRSeq P ℓ : ℝ) ^ hkrsDelta P := by
  classical
  set δ := hkrsDelta P
  have hr_ge16 : ∀ m, 1 ≤ m → (16 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm)
    exact_mod_cast this
  have hr_ge1 : ∀ m, 1 ≤ m → (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  let IsCutReg (m : ℕ) (hm : m ≤ H.K) (R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩)) : Prop :=
    ∃ v ∈ CutVert g H hV.numRegions_zero ℓ hℓK.le, H.anc hV.numRegions_zero m hm v = R
  let OCut (m : ℕ) : ℕ :=
    if hm : m ≤ H.K then
      (rootCall.callsAtLevel m hm).countP fun c ↦
        decide (IsCutReg m hm c.reg ∧ OverStart g isSource H hV.numRegions_zero c)
    else 0
  let XCut (m : ℕ) : ℕ :=
    if hm : m ≤ H.K then
      (rootCall.callsAtLevel m hm).countP fun c ↦
        decide (IsCutReg m hm c.reg ∧ Cross g isSource H hV.numRegions_zero c)
    else 0
  -- Number of `IsCutReg m` regions is `≤ |CutVert ℓ| ≤ 4 * N_ℓ`.
  have hcard_cutReg : ∀ m (hm : m ≤ H.K),
      (Finset.univ.filter fun R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩) ↦
          IsCutReg m hm R).card ≤ 4 * H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ := by
    intro m hm
    have hsub : (Finset.univ.filter fun R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hm⟩) ↦
          IsCutReg m hm R) ⊆
        (CutVert g H hV.numRegions_zero ℓ hℓK.le).image (H.anc hV.numRegions_zero m hm) := by
      intro R hR
      obtain ⟨v, hv, hanc⟩ := (Finset.mem_filter.mp hR).2
      exact Finset.mem_image.mpr ⟨v, hv, hanc⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      (card_cutVert_le hV hin hℓ1 hℓK)
  -- Per-level `XCut m ≤ 4 * N_ℓ * (1 + 3 * C_reg * r_m) + OCut m` for `1 ≤ m < H.K`.
  have hXCut_le : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      XCut m ≤ 4 * H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ *
          (1 + 3 * C_reg * hkrsRSeq P m) + OCut m := by
    intro m hm1 hmK
    simp only [XCut, OCut, dite_eq_left hmK.le]
    rw [← sum_countP_by_reg HKRSCall.reg _ (rootCall.callsAtLevel m hmK.le),
      ← sum_countP_by_reg HKRSCall.reg _ (rootCall.callsAtLevel m hmK.le)]
    have hterm : ∀ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
        ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
          (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧ Cross g isSource H hV.numRegions_zero c)) ≤
        (if IsCutReg m hmK.le R then 1 + 3 * C_reg * hkrsRSeq P m else 0) +
        ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
          (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧
            OverStart g isSource H hV.numRegions_zero c)) := by
      intro R
      by_cases hR : IsCutReg m hmK.le R
      · rw [ite_eq_left hR]
        have hcr := cross_region_le hg rootCall hroot m hmK R
        have htail := card_tailIn_le_region hV hin hm1 hmK R
        have heq1 : ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
              (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧
                Cross g isSource H hV.numRegions_zero c)) =
            ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
              (fun c ↦ decide (Cross g isSource H hV.numRegions_zero c)) := by
          apply List.countP_congr; intro c hc
          have hce : c.reg = R := of_decide_eq_true (List.mem_filter.mp hc).2
          rw [hce]; simp [hR]
        have heq2 : ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
              (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧
                OverStart g isSource H hV.numRegions_zero c)) =
            ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
              (fun c ↦ decide (OverStart g isSource H hV.numRegions_zero c)) := by
          apply List.countP_congr; intro c hc
          have hce : c.reg = R := of_decide_eq_true (List.mem_filter.mp hc).2
          rw [hce]; simp [hR]
        rw [heq1, heq2]; omega
      · rw [ite_eq_right hR]
        have h0 : ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
            (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧
              Cross g isSource H hV.numRegions_zero c)) = 0 := by
          apply List.countP_eq_zero.mpr; intro c hc hdec
          have hce : c.reg = R := of_decide_eq_true (List.mem_filter.mp hc).2
          rw [hce] at hdec; simp [hR] at hdec
        rw [h0]; exact Nat.zero_le _
    calc
      _ ≤ ∑ R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩),
            ((if IsCutReg m hmK.le R then 1 + 3 * C_reg * hkrsRSeq P m else 0) +
              ((rootCall.callsAtLevel m hmK.le).filter fun c ↦ decide (c.reg = R)).countP
                (fun c ↦ decide (IsCutReg m hmK.le c.reg ∧
                  OverStart g isSource H hV.numRegions_zero c))) :=
                    Finset.sum_le_sum fun R _ ↦ hterm R
      _ = (Finset.univ.filter fun R : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩) ↦
            IsCutReg m hmK.le R).card * (1 + 3 * C_reg * hkrsRSeq P m) + _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          add_zero, smul_eq_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hcard_cutReg m hmK.le)) _
  -- Upward step for `OCut`: for `m < ℓ`, `OCut m ≤ α_{m+1} * (OCut (m+1) + XCut (m+1))`.
  have hOCut_step : ∀ m (hm : m < ℓ),
      OCut m ≤ hkrsAlphaSeq P (m + 1) * (OCut (m + 1) + XCut (m + 1)) := by
    intro m hm
    have hm1 : m + 1 < H.K := by omega
    have hcl : ∀ (r : Fin (H.numRegions ⟨m, Nat.lt_succ_of_le (by omega)⟩)),
        IsCutReg m (by omega) r →
        IsCutReg (m + 1) hm1.le (vget (H.parent ⟨m, by omega⟩) r) := by
      rintro r ⟨v, hv, hanc⟩
      exact ⟨v, hv, by rw [H.anc_succ, hanc]⟩
    have hlem := overStart_subset_le hg rootCall hroot m hm1 (IsCutReg m (by omega))
      (IsCutReg (m + 1) hm1.le) hcl
    simpa [OCut, XCut, show m ≤ H.K by omega, hm1.le] using hlem
  -- At level `ℓ`: `OCut ℓ + XCut ℓ ≤ 7 * N_ℓ + 2 * hkrsO g isSource hV.numRegions_zero rootCall ℓ`.
  have hOX_top : OCut ℓ + XCut ℓ ≤ 7 * H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ +
      2 * hkrsO g isSource hV.numRegions_zero rootCall ℓ := by
    have hO_sub : OCut ℓ ≤ hkrsO g isSource hV.numRegions_zero rootCall ℓ := by
      rw [hkrsO_eq g isSource hV.numRegions_zero rootCall hℓK.le]
      simp only [OCut, dite_eq_left hℓK.le]
      apply List.countP_mono_left; intro c _ h; simp only [decide_eq_true_eq] at h ⊢; exact h.2
    have hX_sub : XCut ℓ ≤ hkrsX g isSource hV.numRegions_zero rootCall ℓ := by
      rw [hkrsX_eq g isSource hV.numRegions_zero rootCall hℓK.le]
      simp only [XCut, dite_eq_left hℓK.le]
      apply List.countP_mono_left; intro c _ h; simp only [decide_eq_true_eq] at h ⊢; exact h.2
    have hx := hX_global ℓ hℓ1 hℓK
    omega
  -- Unroll `OCut m` downward from `m = ℓ - 1` to `m = 0`.
  have hOCut_unroll : ∀ d m (hm : m < ℓ), ℓ - 1 - m = d →
      (OCut m : ℝ) ≤
        (∏ i ∈ Finset.Icc (m + 1) ℓ, (2 * (hkrsAlphaSeq P i : ℝ))) *
          (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
            2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) +
        4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
          ∑ j ∈ Finset.Icc (m + 1) (ℓ - 1),
            (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) *
              (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hmeq : m = ℓ - 1 := by omega
      subst hmeq
      have hsub : ℓ - 1 + 1 = ℓ := by omega
      have h1 : (OCut (ℓ - 1) : ℝ) ≤ (hkrsAlphaSeq P ℓ : ℝ) *
          (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
            2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) := by
        have hA := hOCut_step (ℓ - 1) hm
        rw [hsub] at hA
        exact_mod_cast hA.trans (Nat.mul_le_mul_left _ hOX_top)
      have hemp : Finset.Icc (ℓ - 1 + 1) (ℓ - 1) = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, hsub, Finset.Icc_self, Finset.prod_singleton, Finset.sum_empty, mul_zero,
        add_zero]
      have hnn : 0 ≤ (hkrsAlphaSeq P ℓ : ℝ) *
          (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
            2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) := by
        positivity
      nlinarith
    | succ d ih =>
      intro m hm hd
      have hm1 : m + 1 < ℓ := by omega
      have hprev := ih (m + 1) hm1 (by omega)
      have hst : (OCut m : ℝ) ≤ (hkrsAlphaSeq P (m + 1) : ℝ) *
          (2 * (OCut (m + 1) : ℝ) +
            4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
              (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P (m + 1) : ℝ))) := by
        have hA := hOCut_step m hm
        have hB := hXCut_le (m + 1) (by omega) (by omega)
        have hC : OCut m ≤ hkrsAlphaSeq P (m + 1) *
            (2 * OCut (m + 1) + 4 * H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ *
              (1 + 3 * C_reg * hkrsRSeq P (m + 1))) :=
          hA.trans (Nat.mul_le_mul_left _ (by omega))
        exact_mod_cast hC
      have hIcc1 : Finset.Icc (m + 1) ℓ = insert (m + 1) (Finset.Icc (m + 2) ℓ) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc2 : Finset.Icc (m + 1) (ℓ - 1) =
          insert (m + 1) (Finset.Icc (m + 2) (ℓ - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc1, Finset.prod_insert (by simp), hIcc2, Finset.sum_insert (by simp),
        Finset.Icc_self, Finset.prod_singleton]
      have hprod_mul : ∀ j ∈ Finset.Icc (m + 2) (ℓ - 1),
          (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) *
            ((∏ i ∈ Finset.Icc (m + 2) j, (2 * (hkrsAlphaSeq P i : ℝ))) *
              (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ))) =
          (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) *
            (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ)) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hI : Finset.Icc (m + 1) j = insert (m + 1) (Finset.Icc (m + 2) j) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.prod_insert (by simp)]
        ring
      have hmul1 : (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) * (OCut (m + 1) : ℝ) ≤
          (2 * (hkrsAlphaSeq P (m + 1) : ℝ) *
            ∏ i ∈ Finset.Icc (m + 2) ℓ, (2 * (hkrsAlphaSeq P i : ℝ))) *
            (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
              2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) +
          4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
            ∑ j ∈ Finset.Icc (m + 2) (ℓ - 1),
              (∏ i ∈ Finset.Icc (m + 1) j, (2 * (hkrsAlphaSeq P i : ℝ))) *
                (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ)) := by
        calc
          (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) * (OCut (m + 1) : ℝ)
              ≤ (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) * _ :=
            mul_le_mul_of_nonneg_left hprev (by positivity)
          _ = (2 * (hkrsAlphaSeq P (m + 1) : ℝ) *
                ∏ i ∈ Finset.Icc (m + 2) ℓ, (2 * (hkrsAlphaSeq P i : ℝ))) *
                (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
                  2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) +
              4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
                ∑ j ∈ Finset.Icc (m + 2) (ℓ - 1),
                  (2 * (hkrsAlphaSeq P (m + 1) : ℝ)) *
                    ((∏ i ∈ Finset.Icc (m + 2) j, (2 * (hkrsAlphaSeq P i : ℝ))) *
                      (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ))) := by
            rw [← Finset.mul_sum]; ring
          _ = _ := by congr 2; exact Finset.sum_congr rfl hprod_mul
      have hnn_term : 0 ≤ (hkrsAlphaSeq P (m + 1) : ℝ) *
          (4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
            (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P (m + 1) : ℝ))) := by positivity
      nlinarith
  have h0 := hOCut_unroll (ℓ - 1) 0 (by omega) (by omega)
  have hOCut0_eq : OCut 0 = (rootCall.callsAtLevel 0 (Nat.zero_le _)).countP fun c ↦
      decide (Fin.cast hV.numRegions_zero c.reg ∈ CutVert g H hV.numRegions_zero ℓ hℓK.le ∧
        OverStart g isSource H hV.numRegions_zero c) := by
    simp only [OCut, dite_eq_left (Nat.zero_le H.K)]
    apply List.countP_congr
    intro c _
    suffices hiff : IsCutReg 0 (Nat.zero_le _) c.reg ↔
        Fin.cast hV.numRegions_zero c.reg ∈ CutVert g H hV.numRegions_zero ℓ hℓK.le by
      simp [hiff]
    constructor
    · rintro ⟨v, hv, hanc⟩
      rw [RegionHierarchy.anc_zero] at hanc
      have hveq : Fin.cast hV.numRegions_zero c.reg = v := by
        rw [← hanc]; exact Fin.cast_cast _ _
      rwa [hveq]
    · intro hmem
      exact ⟨Fin.cast hV.numRegions_zero c.reg, hmem, by
        rw [RegionHierarchy.anc_zero]; exact Fin.cast_cast _ _⟩
  rw [← hOCut0_eq]
  have hprod_ℓ := hkrsProdTwoAlpha_le P hℓ1
  have hsum_j : ∑ j ∈ Finset.Icc 1 (ℓ - 1),
        (∏ i ∈ Finset.Icc 1 j, (2 * (hkrsAlphaSeq P i : ℝ))) *
          (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ)) ≤
      (1 + 3 * (C_reg : ℝ)) * (2 * (hkrsRSeq P ℓ : ℝ) ^ δ) := by
    have hterm_j : ∀ j ∈ Finset.Icc 1 (ℓ - 1),
        (∏ i ∈ Finset.Icc 1 j, (2 * (hkrsAlphaSeq P i : ℝ))) *
          (1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ)) ≤
        (1 + 3 * (C_reg : ℝ)) * (hkrsRSeq P j : ℝ) ^ 2 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hpr := hkrsProdTwoAlpha_le P hj.1
      have h4δ_le : (hkrsRSeq P j : ℝ) ^ (4 * δ) ≤ (hkrsRSeq P j : ℝ) := by
        have h41 : 4 * δ ≤ (1 : ℝ) := by dsimp only [δ]; linarith [hkrsDelta_lt_seventh P]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hr_ge1 j hj.1) h41
      have hr1 := hr_ge1 j hj.1
      have h13 : 1 + 3 * (C_reg : ℝ) * (hkrsRSeq P j : ℝ) ≤
          (1 + 3 * (C_reg : ℝ)) * (hkrsRSeq P j : ℝ) := by linarith
      have hmul := mul_le_mul (hpr.trans h4δ_le) h13 (by positivity) (by positivity)
      linarith
    calc
      _ ≤ ∑ j ∈ Finset.Icc 1 (ℓ - 1), (1 + 3 * (C_reg : ℝ)) * (hkrsRSeq P j : ℝ) ^ 2 :=
        Finset.sum_le_sum hterm_j
      _ = (1 + 3 * (C_reg : ℝ)) * ∑ j ∈ Finset.Icc 1 (ℓ - 1), (hkrsRSeq P j : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
      _ ≤ (1 + 3 * (C_reg : ℝ)) * (2 * (hkrsRSeq P ℓ : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (hkrs_sum_sq_le_next_rpow P hℓ1) (by positivity)
  calc
    (OCut 0 : ℝ)
        ≤ (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
            (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
              2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ)) +
          4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) *
            ((1 + 3 * (C_reg : ℝ)) * (2 * (hkrsRSeq P ℓ : ℝ) ^ δ)) := by
      have hA := mul_le_mul_of_nonneg_right hprod_ℓ (by positivity :
        0 ≤ 7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
          2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ))
      have hB := mul_le_mul_of_nonneg_left hsum_j (by positivity :
        0 ≤ 4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ))
      linarith
    _ = _ := by ring

/-- Part 4: Level-0 `vertexProcessCost` sum bound across all cut levels `1 ≤ ℓ < H.K`. -/
private theorem hkrs_vertex_sum_bound {N : ℕ} {g : AdjDigraph ℝ N} (hg : g.NonnegWeights)
    (hout : ∀ x, g.outDeg x ≤ 3) (hin : ∀ y, g.inDeg y ≤ 3)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    {hV : H.Valid g P n C_div C_reg} {isSource : Vector Bool N} {topLimit : ℕ}
    (rootCall : HKRSCall H H.K le_rfl)
    (hroot : rootCall.Valid g isSource P n C_div C_reg hV topLimit)
    (hX_global : ∀ m (_ : 1 ≤ m) (hmK : m < H.K),
      hkrsX g isSource hV.numRegions_zero rootCall m ≤
        7 * H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ +
          hkrsO g isSource hV.numRegions_zero rootCall m)
    (hO_bound : ∀ m (_ : m < H.K),
      (hkrsO g isSource hV.numRegions_zero rootCall m : ℝ) ≤
        7 * max 0 C_div * (1 - (2 : ℝ) ^ (-(3 * hkrsDelta P)))⁻¹ * (n : ℝ) *
          ((hkrsRSeq P (m + 1) : ℝ) ^ (3 * hkrsDelta P))⁻¹)
    (hE0_le : (hkrsE rootCall 0 : ℝ) ≤
      (N : ℝ) + 7 * max 0 C_div * (1 - (2 : ℝ) ^ (-(3 * hkrsDelta P)))⁻¹ * (n : ℝ)) :
    let Cd := max 0 C_div
    let δ := hkrsDelta P
    let G2 := (1 - (2 : ℝ) ^ (-(2 * δ)))⁻¹
    let G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
    let G5 := (1 - (2 : ℝ) ^ (-(5 * δ)))⁻¹
    let G6 := (1 - (2 : ℝ) ^ (-(6 * δ)))⁻¹
    let H0 := hkrsHeapOpCost P C_reg 0
    let HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
    let CO := 7 * Cd * G3
    ((rootCall.callsAtLevel 0 (Nat.zero_le _)).map fun u ↦
        vertexProcessCost g H hV.numRegions_zero P C_reg
          (Fin.cast hV.numRegions_zero u.reg)).sum ≤
      (3 * (2 + H0) * (1 + CO) +
        3 * HC * (4 * Cd * G6 + 7 * Cd * G2 + 2 * CO * G2 +
          8 * (1 + 3 * (C_reg : ℝ)) * Cd * G5)) * ((N : ℝ) + (n : ℝ) + 1) := by
  classical
  set Cd := max 0 C_div
  set δ := hkrsDelta P
  have hδ : 0 < δ := hkrsDelta_pos P
  have hgeom_pos : ∀ c : ℝ, 0 < c → 0 < (1 - (2 : ℝ) ^ (-c))⁻¹ := hkrsGeom_pos
  set G1 := (1 - (2 : ℝ) ^ (-δ))⁻¹
  set G2 := (1 - (2 : ℝ) ^ (-(2 * δ)))⁻¹
  set G3 := (1 - (2 : ℝ) ^ (-(3 * δ)))⁻¹
  set G5 := (1 - (2 : ℝ) ^ (-(5 * δ)))⁻¹
  set G6 := (1 - (2 : ℝ) ^ (-(6 * δ)))⁻¹
  have hG1 : 0 < G1 := hkrsGeom_pos δ hδ
  have hG2 : 0 < G2 := hkrsGeom_pos (2 * δ) (by linarith)
  have hG3 : 0 < G3 := hkrsGeom_pos (3 * δ) (by linarith)
  have hG5 : 0 < G5 := hkrsGeom_pos (5 * δ) (by linarith)
  have hG6 : 0 < G6 := hkrsGeom_pos (6 * δ) (by linarith)
  set H0 := hkrsHeapOpCost P C_reg 0
  set HC := 3 * (Nat.clog 2 C_reg : ℝ) + 17
  set CO := 7 * Cd * G3
  set Cemp := 7 * Cd + 2 * CO
  set CE := 1 + CO + Cemp * G3 + Cemp
  have hCd_nn : 0 ≤ Cd := le_max_left _ _
  have hH0_pos : 0 < H0 := hkrsHeapOpCost_pos P C_reg 0
  have hHC_pos : 0 < HC := by positivity
  have hCO_nn : 0 ≤ CO := by positivity
  have hCemp_nn : 0 ≤ Cemp := by positivity
  have hCE_pos : 1 ≤ CE := by
    have : 0 ≤ CO + Cemp * G3 + Cemp := by positivity
    linarith
  have hr_ge16 : ∀ m, 1 ≤ m → (16 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    have := (hkrsRBase_ge_sixteen P).trans (hkrsRSeq_ge_base P hm)
    exact_mod_cast this
  have hr_pos : ∀ m, 1 ≤ m → (0 : ℝ) < (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hr_ge1 : ∀ m, 1 ≤ m → (1 : ℝ) ≤ (hkrsRSeq P m : ℝ) := fun m hm ↦ by
    linarith [hr_ge16 m hm]
  have hnum_le : ∀ m (hm1 : 1 ≤ m) (hmK : m < H.K),
      (H.numRegions ⟨m, Nat.lt_succ_of_le hmK.le⟩ : ℝ) ≤
        Cd * (n : ℝ) / (hkrsRSeq P m : ℝ) ^ (1 - P.c) := hkrsNumRegions_le hV
  have hcut_over_bound := fun ℓ hℓ1 hℓK ↦
    hkrs_cut_over_bound hg hin rootCall hroot hX_global ℓ hℓ1 hℓK
  -- Per-vertex upper bound: `vertexProcessCost v ≤ 3 * (2 + H0) + 3 * ∑_{ℓ=1}^{K-1} [v ∈ CutVert
  -- ℓ] * hkrsHeapOpCost ℓ`.
  have hvc_le : ∀ v : Fin N,
      vertexProcessCost g H hV.numRegions_zero P C_reg v ≤
        3 * (2 + H0) +
        ∑ ℓ ∈ Finset.Ico 1 H.K,
          if hℓ : ℓ < H.K then
            if v ∈ CutVert g H hV.numRegions_zero ℓ hℓ.le then
              3 * hkrsHeapOpCost P C_reg ℓ
            else 0
          else 0 := by
    intro v
    rw [vertexProcessCost_eq]
    have hlen : (vget g.outAdj v).length ≤ 3 := by rw [← AdjDigraph.outDeg_eq]; exact hout v
    have hper_e : ∀ e ∈ vget g.outAdj v,
        (2 + hkrsHeapOpCost P C_reg 0 +
          ∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              if H.anc hV.numRegions_zero ℓ hℓ.le v ≠ H.anc hV.numRegions_zero ℓ hℓ.le e.1 then
                hkrsHeapOpCost P C_reg ℓ
              else 0
            else 0) ≤
        (2 + H0) +
          ∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              if v ∈ CutVert g H hV.numRegions_zero ℓ hℓ.le then
                hkrsHeapOpCost P C_reg ℓ
              else 0
            else 0 := by
      intro e he
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro ℓ _
      split_ifs with hℓ hne hcut
      · exact le_rfl
      · exfalso; apply hcut
        rw [mem_cutVert_iff]
        exact ⟨e.1, e.2, (AdjDigraph.hasEdge_iff g v e.1 e.2).mpr he, hne⟩
      · exact (hkrsHeapOpCost_pos P C_reg ℓ).le
      · exact le_rfl
      · exact le_rfl
    have hsum_e : ∀ (L : List (Fin N × ℝ)) (f : Fin N × ℝ → ℝ) (B : ℝ),
        0 ≤ B → (∀ e ∈ L, f e ≤ B) → (L.map f).sum ≤ (L.length : ℝ) * B := by
      intro L f B hB
      induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have h1 := h x (List.mem_cons_self ..)
        have h2 := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
        linarith
    have hB_nn : 0 ≤ (2 + H0) + ∑ ℓ ∈ Finset.Ico 1 H.K,
        if hℓ : ℓ < H.K then
          if v ∈ CutVert g H hV.numRegions_zero ℓ hℓ.le then hkrsHeapOpCost P C_reg ℓ else 0
        else 0 := by
      apply add_nonneg (by linarith)
      exact Finset.sum_nonneg fun ℓ _ ↦ by
        split_ifs
        · exact (hkrsHeapOpCost_pos P C_reg ℓ).le
        · exact le_rfl
        · exact le_rfl
    have h1 := hsum_e (vget g.outAdj v) _ _ hB_nn hper_e
    have hlenR : ((vget g.outAdj v).length : ℝ) ≤ 3 := by exact_mod_cast hlen
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hlenR hB_nn)
    rw [mul_add, Finset.mul_sum] at h2
    refine h2.trans (add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦ ?_))
    split_ifs <;> simp
  -- Sum `hvc_le` over `L0 := rootCall.callsAtLevel 0 (Nat.zero_le _)` and swap sums!
  set L0 := rootCall.callsAtLevel 0 (Nat.zero_le _)
  have hswap : (L0.map fun u ↦ 3 * (2 + H0) + ∑ ℓ ∈ Finset.Ico 1 H.K,
          if hℓ : ℓ < H.K then
            if Fin.cast hV.numRegions_zero u.reg ∈ CutVert g H hV.numRegions_zero ℓ hℓ.le then
              3 * hkrsHeapOpCost P C_reg ℓ
            else 0
          else 0).sum =
      3 * (2 + H0) * (L0.length : ℝ) +
      ∑ ℓ ∈ Finset.Ico 1 H.K,
        if hℓ : ℓ < H.K then
          3 * hkrsHeapOpCost P C_reg ℓ *
            ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
              CutVert g H hV.numRegions_zero ℓ hℓ.le)) : ℝ)
        else 0 := by
    clear hvc_le
    induction L0 with
    | nil => simp
    | cons u rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        List.countP_cons, ih]
      have hadd_sum :
          (∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              if Fin.cast hV.numRegions_zero u.reg ∈ CutVert g H hV.numRegions_zero ℓ hℓ.le then
                3 * hkrsHeapOpCost P C_reg ℓ
              else 0
            else 0) +
          (∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              3 * hkrsHeapOpCost P C_reg ℓ *
                ((rest.countP fun x ↦ decide (Fin.cast hV.numRegions_zero x.reg ∈
                  CutVert g H hV.numRegions_zero ℓ hℓ.le)) : ℝ)
            else 0) =
          ∑ ℓ ∈ Finset.Ico 1 H.K,
            if hℓ : ℓ < H.K then
              3 * hkrsHeapOpCost P C_reg ℓ *
                (((rest.countP fun x ↦ decide (Fin.cast hV.numRegions_zero x.reg ∈
                    CutVert g H hV.numRegions_zero ℓ hℓ.le)) +
                  if decide (Fin.cast hV.numRegions_zero u.reg ∈
                    CutVert g H hV.numRegions_zero ℓ hℓ.le) = true then 1 else 0 : ℕ) : ℝ)
            else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ℓ _
        by_cases hℓ : ℓ < H.K
        · rw [dite_eq_left hℓ, dite_eq_left hℓ, dite_eq_left hℓ]
          by_cases hmem : Fin.cast hV.numRegions_zero u.reg ∈
              CutVert g H hV.numRegions_zero ℓ hℓ.le
          · simp [hmem]; ring
          · simp [hmem]
        · rw [dite_eq_right hℓ, dite_eq_right hℓ, dite_eq_right hℓ, add_zero]
      simp only [Nat.cast_add] at hadd_sum
      linarith
  have hmap_le : ∀ (L : List (HKRSCall H 0 (Nat.zero_le _)))
    (f1 f2 : HKRSCall H 0 (Nat.zero_le _) → ℝ),
      (∀ u ∈ L, f1 u ≤ f2 u) → (L.map f1).sum ≤ (L.map f2).sum := by
    intro L f1 f2
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (List.mem_cons_self ..))
        (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
  have hstep1 :=
    (hmap_le L0 _ _ fun u _ ↦ hvc_le (Fin.cast hV.numRegions_zero u.reg)).trans hswap.le
  -- Bound each level `ℓ ∈ [1, H.K - 1]` term in the cut-edge propagation sum!
  have hIco_eq : Finset.Ico 1 H.K = Finset.Icc 1 (H.K - 1) := by
    have := H.hK; ext ℓ; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco_eq] at hstep1
  have hcut_term : ∀ ℓ ∈ Finset.Icc 1 (H.K - 1),
      (if hℓ : ℓ < H.K then
        3 * hkrsHeapOpCost P C_reg ℓ *
          ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
            CutVert g H hV.numRegions_zero ℓ hℓ.le)) : ℝ)
      else 0) ≤
      3 * HC * (4 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ +
        7 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ +
        2 * CO * (n : ℝ) * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ +
        8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹) := by
    intro ℓ hℓmem
    rw [Finset.mem_Icc] at hℓmem
    have hℓK : ℓ < H.K := by omega
    rw [dite_eq_left hℓK, hkrsHeapOpCost_pos_level P C_reg hℓmem.1]
    have hcnt1 := level0_count_subset_le hg rootCall hroot
      (CutVert g H hV.numRegions_zero ℓ hℓK.le)
    have hcard := card_cutVert_le hV hin hℓmem.1 hℓK
    have hcntR : ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
          CutVert g H hV.numRegions_zero ℓ hℓK.le)) : ℝ) ≤
        4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) +
        ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
          CutVert g H hV.numRegions_zero ℓ hℓK.le ∧
          OverStart g isSource H hV.numRegions_zero u)) : ℝ) := by
      exact_mod_cast hcnt1.trans (Nat.add_le_add_right hcard _)
    have hov := hcut_over_bound ℓ hℓmem.1 hℓK
    have hnum := hnum_le ℓ hℓmem.1 hℓK
    have hOℓ := hO_bound ℓ hℓK
    have hrp := hr_pos ℓ hℓmem.1
    have hrp1 := hr_pos (ℓ + 1) (by omega)
    -- Four clean power identities:
    have hp6 : (hkrsRSeq P ℓ : ℝ) ^ δ / (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c) =
        ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ := by
      have ha : 6 * δ + δ = 1 - P.c := by dsimp [δ]; rw [hkrsDelta_eq]; ring
      rw [← ha, Real.rpow_add hrp, div_eq_mul_inv, mul_inv]
      have hne : (hkrsRSeq P ℓ : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hrp _).ne'
      field_simp [hne]
    have hp5 : (hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ δ /
          (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c) = ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹ := by
      have ha : 5 * δ + (δ + δ) = 1 - P.c := by dsimp [δ]; rw [hkrsDelta_eq]; ring
      rw [← Real.rpow_add hrp, div_eq_mul_inv, ← ha, Real.rpow_add hrp (5 * δ) (δ + δ), mul_inv]
      have hne : (hkrsRSeq P ℓ : ℝ) ^ (δ + δ) ≠ 0 := (Real.rpow_pos_of_pos hrp _).ne'
      field_simp [hne]
    have hp2 : (hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) /
          (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c) = ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ := by
      have ha : 2 * δ + (δ + 4 * δ) = 1 - P.c := by dsimp [δ]; rw [hkrsDelta_eq]; ring
      rw [← Real.rpow_add hrp, div_eq_mul_inv, ← ha, Real.rpow_add hrp (2 * δ) (δ + 4 * δ), mul_inv]
      have hne : (hkrsRSeq P ℓ : ℝ) ^ (δ + 4 * δ) ≠ 0 := (Real.rpow_pos_of_pos hrp _).ne'
      field_simp [hne]
    have hp2_next : (hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
          ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (3 * δ))⁻¹ ≤ ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ := by
      have h5δ_le : (hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) ≤
          (hkrsRSeq P (ℓ + 1) : ℝ) ^ δ := by
        rw [← Real.rpow_add hrp]
        have h1 : (hkrsRSeq P ℓ : ℝ) ^ (δ + 4 * δ) ≤ (hkrsRSeq P ℓ : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hr_ge1 ℓ hℓmem.1)
            (by dsimp only [δ]; linarith [hkrsDelta_lt_seventh P])
        rw [Real.rpow_two] at h1
        exact h1.trans (hkrsRSeq_sq_le_next P hℓmem.1)
      have hmul := mul_le_mul_of_nonneg_right h5δ_le (by positivity :
        0 ≤ ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (3 * δ))⁻¹)
      have hrew : (hkrsRSeq P (ℓ + 1) : ℝ) ^ δ * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (3 * δ))⁻¹ =
          ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ := by
        have ha : 2 * δ + δ = 3 * δ := by ring
        rw [← ha, Real.rpow_add hrp1, mul_inv]
        have hne : (hkrsRSeq P (ℓ + 1) : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hrp1 _).ne'
        field_simp [hne]
      rwa [hrew] at hmul
    -- Combine the 4 terms cleanly.
    have ht1 : (hkrsRSeq P ℓ : ℝ) ^ δ * (4 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ)) ≤
        4 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ := by
      calc
        _ ≤ (hkrsRSeq P ℓ : ℝ) ^ δ * (4 * (Cd * (n : ℝ) / (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
        _ = 4 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ δ / (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c)) := by
          ring
        _ = _ := by rw [hp6]
    have ht2 : (hkrsRSeq P ℓ : ℝ) ^ δ * ((hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
          (7 * (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ))) ≤
        7 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ := by
      calc
        _ ≤ (hkrsRSeq P ℓ : ℝ) ^ δ * ((hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
              (7 * (Cd * (n : ℝ) / (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum (by norm_num))
              (by positivity)) (by positivity)
        _ = 7 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) /
              (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c)) := by ring
        _ = _ := by rw [hp2]
    have ht3 : (hkrsRSeq P ℓ : ℝ) ^ δ * ((hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
        (2 * (hkrsO g isSource hV.numRegions_zero rootCall ℓ : ℝ))) ≤
        2 * CO * (n : ℝ) * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ := by
      calc
        _ ≤ (hkrsRSeq P ℓ : ℝ) ^ δ * ((hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
              (2 * (CO * (n : ℝ) * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (3 * δ))⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOℓ (by norm_num))
              (by positivity)) (by positivity)
        _ = 2 * CO * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ (4 * δ) *
              ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (3 * δ))⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp2_next (by positivity)
    have ht4 : (hkrsRSeq P ℓ : ℝ) ^ δ * (8 * (1 + 3 * (C_reg : ℝ)) *
          (H.numRegions ⟨ℓ, Nat.lt_succ_of_le hℓK.le⟩ : ℝ) * (hkrsRSeq P ℓ : ℝ) ^ δ) ≤
        8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹ := by
      calc
        _ ≤ (hkrsRSeq P ℓ : ℝ) ^ δ * (8 * (1 + 3 * (C_reg : ℝ)) *
              (Cd * (n : ℝ) / (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c)) * (hkrsRSeq P ℓ : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)) (by positivity)
        _ = 8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) *
              ((hkrsRSeq P ℓ : ℝ) ^ δ * (hkrsRSeq P ℓ : ℝ) ^ δ /
                (hkrsRSeq P ℓ : ℝ) ^ (1 - P.c)) := by ring
        _ = _ := by rw [hp5]
    have hcomb_ℓ : (hkrsRSeq P ℓ : ℝ) ^ δ *
          ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
            CutVert g H hV.numRegions_zero ℓ hℓK.le)) : ℝ) ≤
        4 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ +
        7 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ +
        2 * CO * (n : ℝ) * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ +
        8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹ := by
      have hstep := mul_le_mul_of_nonneg_left (hcntR.trans (add_le_add le_rfl hov))
        (by positivity : 0 ≤ (hkrsRSeq P ℓ : ℝ) ^ δ)
      linarith
    have hscale := mul_le_mul_of_nonneg_left hcomb_ℓ (by positivity : 0 ≤ 3 * HC)
    dsimp only [HC] at hscale ⊢
    linarith
  -- Sum `hcut_term` over `ℓ ∈ Icc 1 (H.K - 1)` via `hkrsGeomSum_le`!
  have hgeom_bound : ∀ e : ℝ, 0 < e → ∀ (a b : ℕ), 1 ≤ a →
      ∑ ℓ ∈ Finset.Icc a b, ((hkrsRSeq P ℓ : ℝ) ^ e)⁻¹ ≤ (1 - (2 : ℝ) ^ (-e))⁻¹ := by
    intro e he a b ha
    have h1 := hkrsGeomSum_le P he ha b
    have hinv1 : ((hkrsRSeq P a : ℝ) ^ e)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow (hr_ge1 a ha) he.le)
    have hmul := mul_le_mul_of_nonneg_left hinv1 (hgeom_pos e he).le
    linarith
  have hs6 := hgeom_bound (6 * δ) (by linarith) 1 (H.K - 1) le_rfl
  have hs5 := hgeom_bound (5 * δ) (by linarith) 1 (H.K - 1) le_rfl
  have hs2 := hgeom_bound (2 * δ) (by linarith) 1 (H.K - 1) le_rfl
  have hs2_shift : ∑ ℓ ∈ Finset.Icc 1 (H.K - 1), ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ ≤ G2 := by
    have hrew : ∑ ℓ ∈ Finset.Icc 1 (H.K - 1), ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ =
        ∑ j ∈ Finset.Icc 2 H.K, ((hkrsRSeq P j : ℝ) ^ (2 * δ))⁻¹ := by
      apply Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
      · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hrew]
    exact hgeom_bound (2 * δ) (by linarith) 2 H.K (by omega)
  have hcut_total : ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
        (if hℓ : ℓ < H.K then
          3 * hkrsHeapOpCost P C_reg ℓ *
            ((L0.countP fun u ↦ decide (Fin.cast hV.numRegions_zero u.reg ∈
              CutVert g H hV.numRegions_zero ℓ hℓ.le)) : ℝ)
        else 0) ≤
      3 * HC * (4 * Cd * G6 + 7 * Cd * G2 + 2 * CO * G2 +
        8 * (1 + 3 * (C_reg : ℝ)) * Cd * G5) * (n : ℝ) := by
    calc
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
            3 * HC * (4 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ +
              7 * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ +
              2 * CO * (n : ℝ) * ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ +
              8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹) :=
        Finset.sum_le_sum hcut_term
      _ = 3 * HC * (4 * Cd * (n : ℝ) * ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
              ((hkrsRSeq P ℓ : ℝ) ^ (6 * δ))⁻¹ +
            7 * Cd * (n : ℝ) * ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
              ((hkrsRSeq P ℓ : ℝ) ^ (2 * δ))⁻¹ +
            2 * CO * (n : ℝ) * ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
              ((hkrsRSeq P (ℓ + 1) : ℝ) ^ (2 * δ))⁻¹ +
            8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * ∑ ℓ ∈ Finset.Icc 1 (H.K - 1),
              ((hkrsRSeq P ℓ : ℝ) ^ (5 * δ))⁻¹) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * HC * (4 * Cd * (n : ℝ) * G6 + 7 * Cd * (n : ℝ) * G2 + 2 * CO * (n : ℝ) * G2 +
            8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ) * G5) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hs6 (by positivity : 0 ≤ 4 * Cd * (n : ℝ))
        have h2 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 7 * Cd * (n : ℝ))
        have h3 := mul_le_mul_of_nonneg_left hs2_shift (by positivity : 0 ≤ 2 * CO * (n : ℝ))
        have h4 := mul_le_mul_of_nonneg_left hs5
          (by positivity : 0 ≤ 8 * (1 + 3 * (C_reg : ℝ)) * Cd * (n : ℝ))
        linarith
      _ = _ := by ring
  have hL0_le : (L0.length : ℝ) ≤ (1 + CO) * ((N : ℝ) + (n : ℝ)) := by
    rw [hkrsE_eq rootCall (Nat.zero_le H.K)] at hE0_le
    change (L0.length : ℝ) ≤ (N : ℝ) + CO * (n : ℝ) at hE0_le
    have h1 : 0 ≤ CO * (N : ℝ) := by positivity
    have h2 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hCcut_nn : 0 ≤ 3 * HC * (4 * Cd * G6 + 7 * Cd * G2 + 2 * CO * G2 +
      8 * (1 + 3 * (C_reg : ℝ)) * Cd * G5) := by positivity
  nlinarith

/-- Unconditional `O(N + n)` Real-RAM query-cost bound for `hkrsSSSPM` with `topFuel = N + 1` on
any degree-`≤ 3` nonnegative-weight digraph with a valid `RegionHierarchy`. -/
theorem hkrsSSSPM_cost {Q : Type} (inp : Q → ℝ) {N : ℕ} {g : AdjDigraph ℝ N}
    (hg : g.NonnegWeights) (hout : ∀ x, g.outDeg x ≤ 3) (hin : ∀ y, g.inDeg y ≤ 3)
    {P : SepParams} {n : ℕ} {C_div : ℝ} {C_reg : ℕ} {H : RegionHierarchy N}
    (hV : H.Valid g P n C_div C_reg) (isSource : Vector Bool N) :
    ((hkrsSSSPM (R := ℝ) (Q := Q) g H hV.numRegions_zero hV.numRegions_top isSource
        (N + 1)).countQueries (RealOp.honest inp) : ℝ) ≤
      hkrsRunConst P C_div C_reg * ((N : ℝ) + (n : ℝ) + 1) := by
  classical
  rw [hkrsSSSPM_eq, FreeM.countQueries_bind, Nat.cast_add]
  have hinit_cost := initHKRSM_cost (Q := Q) inp hV isSource
  obtain ⟨hdv0, hH0⟩ := initHKRSM_spec (Q := Q) inp hg hV isSource
  set st0 := (initHKRSM (R := ℝ) (Q := Q) H hV.numRegions_zero isSource).eval (RealOp.honest inp)
  let root : Fin (H.numRegions ⟨H.K, Nat.lt_succ_self _⟩) := ⟨0, by rw [hV.numRegions_top]; omega⟩
  obtain ⟨rootCall, _, _, _, hrc_cost, hroot⟩ :=
    extractRegionM_exists_call (Q := Q) inp hg hV H.K le_rfl root (N + 1) st0 hdv0 hH0
      (fun h0 ↦ by have := H.hK; omega)
  rw [← hrc_cost]
  obtain ⟨hX_global, hO_bound, _, hE0_le⟩ := hkrs_overStart_bounds hg hout hin rootCall hroot
  have hheap_sum := hkrs_heap_sum_bound rootCall hroot hX_global hO_bound hE0_le
  have hvertex_sum := hkrs_vertex_sum_bound hg hout hin rootCall hroot hX_global hO_bound hE0_le
  have htel := HKRSCall.Valid.cost_telescope rootCall hroot
  unfold hkrsRunConst
  dsimp only at hheap_sum hvertex_sum ⊢
  linarith

end LinearTimeBound

end Papers.arxiv_1607_02184
