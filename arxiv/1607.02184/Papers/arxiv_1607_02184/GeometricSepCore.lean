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

public import Papers.arxiv_1607_02184.GeometricSepAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Linear-Time Geometric Ball Separators (Dyadic Shell Cut & Step)

Completes the unified deterministic `O(p)` Real-RAM single-separator algorithm `geoSepStepM` for
positive-radius bounded-ply ball systems in any `CoordSpace d E` (Sections 6.3–6.4,
`main.tex:479-514` of David Eppstein, *"Maximizing the Sum of Radii of Disjoint Balls or Disks"*).

## Main definitions

* `dyadicShellCutM`: `O(p)` dyadic-potential interval halving choosing a cut radius `ρ* ∈ (R, 2 R)`
  with no `floor` primitive.
* `partitionBallsM`, `geoSepStepM`: deterministic `O(p)` single-separator step returning
  `(L, R, S)`.
* `geoSepAlpha`, `geoSepBalance`, `geoSepStepConst`: explicit separator size, balance, and cost
  constants.

## Main results

* `geoSepStepM_spec_and_cost`: full partition, separation, balance, `O(p^{1 - 1/d})` separator
  size, and `O(p)` query complexity of `geoSepStepM`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Finset Metric

/-! ### Steps 3–4 Definitions (`dyadicShellCutM`, `partitionBallsM`, `geoSepStepM`) -/

section GeoSepCoreDefs

variable {R Q : Type}

/-- Build interval list `[(dist v i₀ - rad v, dist v i₀ + rad v) | v ∈ vs]`. -/
def buildIntervalsM {n : ℕ} (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R)
    (i₀ : Fin n) : List (Fin n) → RealM R Q (List (R × R))
  | [] => pure []
  | v :: rest => do
    let _ ← rStep
    let dv ← distM v i₀
    let rv ← radM v
    let a ← rSub dv rv
    let b ← rAdd dv rv
    let tail ← buildIntervalsM distM radM i₀ rest
    pure ((a, b) :: tail)

/-- Test whether interval `(a, b)` has an endpoint strictly inside `(L, H)`. -/
def hasEndpointInM (L H a b : R) : RealM R Q (Bool × Bool) := do
  let la ← rLt L a
  let ah ← rLt a H
  let lb ← rLt L b
  let bh ← rLt b H
  pure (la && ah, lb && bh)

/-- Filter `intervals` to those with at least one endpoint strictly inside `(L, H)`. -/
def activeFilterM (L H : R) : List (R × R) → RealM R Q (List (R × R))
  | [] => pure []
  | (a, b) :: rest => do
    let _ ← rStep
    let (ea, eb) ← hasEndpointInM L H a b
    let tail ← activeFilterM L H rest
    if ea || eb then pure ((a, b) :: tail) else pure tail

/-- Compute the scaled potential contribution of one interval `(a, b)` on `[L, H]`. -/
def intervalContribM (pow2kR Rrad L H a b : R) : RealM R Q (R × Bool) := do
  let z ← rOfNat 0
  let lo ← rMax a L
  let hi ← rMin b H
  let diff ← rSub hi lo
  let len ← rMax z diff
  let termLen ← rMul pow2kR len
  let (ea, eb) ← hasEndpointInM L H a b
  let t1 ← if ea then rAdd termLen Rrad else pure termLen
  let t2 ← if eb then rAdd t1 Rrad else pure t1
  pure (t2, ea || eb)

/-- Single pass over active list `A` accumulating `(psiL, psiR, AL, AR)` for halves `[L, M]` and
`[M, H]`. -/
def evalHalvesM (pow2kR Rrad L M H : R) :
    List (R × R) → RealM R Q (R × R × List (R × R) × List (R × R))
  | [] => do
    let z ← rOfNat 0
    pure (z, z, [], [])
  | (a, b) :: rest => do
    let _ ← rStep
    let (cL, actL) ← intervalContribM pow2kR Rrad L M a b
    let (cR, actR) ← intervalContribM pow2kR Rrad M H a b
    let (pL, pR, aL, aR) ← evalHalvesM pow2kR Rrad L M H rest
    let pL' ← rAdd cL pL
    let pR' ← rAdd cR pR
    pure (pL', pR', if actL then (a, b) :: aL else aL, if actR then (a, b) :: aR else aR)

/-- Dyadic halving loop for `rem` steps minimizing `Ψ(L, H) = 2^k Φ(L, H) + R N_end(L, H)`. -/
def dyadicHalveAuxM (pow2kR Rrad : R) : ℕ → R → R → List (R × R) → RealM R Q R
  | 0, L, H, _ => do
    let s ← rAdd L H
    let two ← rOfNat 2
    rDiv s two
  | rem + 1, L, H, A => do
    let _ ← rStep
    let s ← rAdd L H
    let two ← rOfNat 2
    let M ← rDiv s two
    let (pL, pR, aL, aR) ← evalHalvesM pow2kR Rrad L M H A
    let goLeft ← rLe pL pR
    if goLeft then
      dyadicHalveAuxM pow2kR Rrad rem L M aL
    else
      dyadicHalveAuxM pow2kR Rrad rem M H aR

/-- Step 3: choose cut radius `ρ* ∈ (R, 2 R)` in `O(p)` time via dyadic potential halving. -/
def dyadicShellCutM {n : ℕ} (d : ℕ) (distM : Fin n → Fin n → RealM R Q R)
    (radM : Fin n → RealM R Q R) (i₀ : Fin n) (Rrad : R) (vs : List (Fin n)) : RealM R Q R := do
  let intervals ← buildIntervalsM distM radM i₀ vs
  let k := dyadicSteps d vs.length
  let pow2kR ← rOfNat (2 ^ k)
  let two ← rOfNat 2
  let twoR ← rMul two Rrad
  let A0 ← activeFilterM Rrad twoR intervals
  dyadicHalveAuxM pow2kR Rrad k Rrad twoR A0

/-- Partition `vs` into `(L, R, S)` around sphere `S(c_{i₀}, ρ)`. -/
def partitionBallsM {n : ℕ} (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R)
    (i₀ : Fin n) (ρ : R) :
    List (Fin n) → RealM R Q (List (Fin n) × List (Fin n) × List (Fin n))
  | [] => pure ([], [], [])
  | v :: rest => do
    let _ ← rStep
    let dv ← distM v i₀
    let rv ← radM v
    let hi ← rAdd dv rv
    let inL ← rLt hi ρ
    let (l, r, s) ← partitionBallsM distM radM i₀ ρ rest
    if inL then
      pure (v :: l, r, s)
    else
      let lo ← rSub dv rv
      let inR ← rLt ρ lo
      if inR then pure (l, v :: r, s) else pure (l, r, v :: s)

/-- Complete deterministic `O(p)` single-separator step returning `(L, R, S)`. -/
def geoSepStepM {n d : ℕ} (K MU : ℕ) (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R)
    (vs : List (Fin n)) : RealM R Q (List (Fin n) × List (Fin n) × List (Fin n)) :=
  match vs with
  | [] => pure ([], [], [])
  | v0 :: _ => do
    let q ← findQuantileBoxM d coordM v0 vs
    let pr ← findDensePivotM K MU coordM v0 q.1 q.2.2 vs
    let ρ ← dyadicShellCutM d distM radM pr.1 pr.2 vs
    partitionBallsM distM radM pr.1 ρ vs

/-- Separator-size constant `α(d, ply) = 60^d · ply + 6 · ply + 2`. -/
@[expose]
def geoSepAlpha (d ply : ℕ) : ℝ :=
  ((60 ^ d * ply + 6 * ply + 2 : ℕ) : ℝ)

/-- Balance constant `s(d, K) = 1 - 1 / (2 · K^d) ∈ (0, 1)`. -/
@[expose]
noncomputable def geoSepBalance (d K : ℕ) : ℝ :=
  1 - 1 / (2 * (K : ℝ) ^ d)

/-- Linear query-cost constant per vertex for `geoSepStepM`. -/
@[expose]
noncomputable def geoSepStepConst (d K ply Bc Bd Br : ℕ) : ℝ :=
  (d * (Bc + 2006) + K ^ d * (8 * d + d * (Bc + 3) + 3) +
    2 * (Bd + Br) + 58 + 108 * geoSepAlpha d ply : ℝ)

theorem geoSepAlpha_pos (d ply : ℕ) : 0 < geoSepAlpha d ply := by
  unfold geoSepAlpha; positivity

theorem geoSepAlpha_ge_two_mul (d ply : ℕ) :
    (2 * (ply : ℝ)) ≤ geoSepAlpha d ply := by
  unfold geoSepAlpha
  have h60 : 1 ≤ 60 ^ d := Nat.one_le_pow d 60 (by omega)
  have hnat : 2 * ply ≤ 60 ^ d * ply + 6 * ply + 2 := by nlinarith
  exact_mod_cast hnat

theorem geoSepStepConst_nonneg (d K ply Bc Bd Br : ℕ) :
    0 ≤ geoSepStepConst d K ply Bc Bd Br := by
  unfold geoSepStepConst
  have hα := geoSepAlpha_pos d ply
  positivity

theorem geoSepBalance_pos {d K : ℕ} (hK : 5 ≤ K) : 0 < geoSepBalance d K := by
  unfold geoSepBalance
  have h1 : (1 : ℝ) ≤ (K : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K))
  have h2 : 1 / (2 * (K : ℝ) ^ d) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

theorem geoSepBalance_lt_one {d K : ℕ} (hK : 5 ≤ K) : geoSepBalance d K < 1 := by
  unfold geoSepBalance
  have hpos : (0 : ℝ) < 1 / (2 * (K : ℝ) ^ d) := by positivity
  linarith

end GeoSepCoreDefs

/-! ### Correctness and Cost Proofs for `dyadicShellCutM` and `geoSepStepM` -/

section GeoSepCoreProofs

variable {Q : Type} (inp : Q → ℝ)

private noncomputable def endBonus (L H x Rrad : ℝ) : ℝ :=
  if L < x ∧ x < H then Rrad else 0

private theorem endBonus_pos {L H x Rrad : ℝ} (h : L < x ∧ x < H) :
    endBonus L H x Rrad = Rrad := by
  classical
  unfold endBonus
  exact ite_eq_left h

private theorem endBonus_neg {L H x Rrad : ℝ} (h : ¬ (L < x ∧ x < H)) :
    endBonus L H x Rrad = 0 := by
  classical
  unfold endBonus
  exact ite_eq_right h

private theorem endBonus_nonneg {L H x Rrad : ℝ} (hR : 0 ≤ Rrad) :
    0 ≤ endBonus L H x Rrad := by
  by_cases h : L < x ∧ x < H
  · rw [endBonus_pos h]; exact hR
  · rw [endBonus_neg h]

private theorem endBonus_le {L H x Rrad : ℝ} (hR : 0 ≤ Rrad) :
    endBonus L H x Rrad ≤ Rrad := by
  by_cases h : L < x ∧ x < H
  · rw [endBonus_pos h]
  · rw [endBonus_neg h]; exact hR

private theorem endBonus_split_le {L M H x Rrad : ℝ} (hR : 0 ≤ Rrad) (hLM : L ≤ M) (hMH : M ≤ H) :
    endBonus L M x Rrad + endBonus M H x Rrad ≤ endBonus L H x Rrad := by
  by_cases h1 : L < x ∧ x < M
  · have h2 : ¬ (M < x ∧ x < H) := fun h ↦ by linarith
    have h3 : L < x ∧ x < H := ⟨h1.1, lt_of_lt_of_le h1.2 hMH⟩
    rw [endBonus_pos h1, endBonus_neg h2, endBonus_pos h3, add_zero]
  · rw [endBonus_neg h1, zero_add]
    by_cases h2 : M < x ∧ x < H
    · have h3 : L < x ∧ x < H := ⟨lt_of_le_of_lt hLM h2.1, h2.2⟩
      rw [endBonus_pos h2, endBonus_pos h3]
    · rw [endBonus_neg h2]
      exact endBonus_nonneg hR

/-- Exact scaled potential `Ψ(L, H) = pow2k * Φ(L, H) + R * N_end(L, H)` on interval list `xs`. -/
private noncomputable def intervalPsi (pow2k Rrad L H : ℝ) (xs : List (ℝ × ℝ)) : ℝ :=
  (xs.map fun iv ↦
    pow2k * max 0 (min iv.2 H - max iv.1 L) +
    endBonus L H iv.1 Rrad + endBonus L H iv.2 Rrad).sum

private noncomputable def isActIv (L H : ℝ) (iv : ℝ × ℝ) : Bool :=
  decide ((L < iv.1 ∧ iv.1 < H) ∨ (L < iv.2 ∧ iv.2 < H))

private theorem isActIv_eq_true (L H : ℝ) (iv : ℝ × ℝ) :
    isActIv L H iv = true ↔ (L < iv.1 ∧ iv.1 < H) ∨ (L < iv.2 ∧ iv.2 < H) := by
  classical simp [isActIv]

private theorem len_inter_split (a b L M H : ℝ) (hLM : L ≤ M) (hMH : M ≤ H) :
    max 0 (min b M - max a L) + max 0 (min b H - max a M) = max 0 (min b H - max a L) := by
  rcases le_or_gt b a with hba | hab
  · have h1 : min b M ≤ max a L := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    have h2 : min b H ≤ max a M := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    have h3 : min b H ≤ max a L := (min_le_left _ _).trans (hba.trans (le_max_left _ _))
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  · rcases le_total b M with hbM | hMb
    · have h2 : min b H - max a M ≤ 0 := by linarith [min_le_left b H, le_max_right a M]
      rw [max_eq_left h2, add_zero, min_eq_left hbM, min_eq_left (hbM.trans hMH)]
    · rcases le_total a M with haM | hMa
      · rw [min_eq_right hMb, max_eq_right haM]
        have hlo : max a L ≤ M := max_le haM hLM
        have hhi : M ≤ min b H := le_min hMb hMH
        rw [max_eq_right (by linarith : 0 ≤ M - max a L),
          max_eq_right (by linarith : 0 ≤ min b H - M),
          max_eq_right (by linarith : 0 ≤ min b H - max a L)]
        ring
      · have h1 : min b M - max a L ≤ 0 := by linarith [min_le_right b M, le_max_left a L]
        rw [max_eq_left h1, zero_add, max_eq_left hMa, max_eq_left (hLM.trans hMa)]

private theorem intervalPsi_nonneg {pow2k Rrad L H : ℝ} (hp2 : 0 ≤ pow2k) (hR : 0 ≤ Rrad)
    (xs : List (ℝ × ℝ)) : 0 ≤ intervalPsi pow2k Rrad L H xs := by
  induction xs with
  | nil => simp [intervalPsi]
  | cons iv rest ih =>
    simp only [intervalPsi, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : 0 ≤ pow2k * max 0 (min iv.2 H - max iv.1 L) := mul_nonneg hp2 (le_max_left _ _)
    have h2 : 0 ≤ endBonus L H iv.1 Rrad := endBonus_nonneg hR
    have h3 : 0 ≤ endBonus L H iv.2 Rrad := endBonus_nonneg hR
    linarith

private theorem intervalPsi_split_le (pow2k Rrad L M H : ℝ) (hR : 0 ≤ Rrad)
    (hLM : L ≤ M) (hMH : M ≤ H) (xs : List (ℝ × ℝ)) :
    intervalPsi pow2k Rrad L M xs + intervalPsi pow2k Rrad M H xs ≤
      intervalPsi pow2k Rrad L H xs := by
  induction xs with
  | nil => simp [intervalPsi]
  | cons iv rest ih =>
    simp only [intervalPsi, List.map_cons, List.sum_cons] at ih ⊢
    have hlen := len_inter_split iv.1 iv.2 L M H hLM hMH
    have hend1 := endBonus_split_le (x := iv.1) hR hLM hMH
    have hend2 := endBonus_split_le (x := iv.2) hR hLM hMH
    have hm : pow2k * max 0 (min iv.2 M - max iv.1 L) +
        pow2k * max 0 (min iv.2 H - max iv.1 M) =
        pow2k * max 0 (min iv.2 H - max iv.1 L) := by
      rw [← mul_add, hlen]
    linarith

private theorem intervalPsi_nonactive_eq (pow2k Rrad L H : ℝ) (hLH : L < H) (iv : ℝ × ℝ)
    (hnact : isActIv L H iv = false) :
    let M := (L + H) / 2
    (pow2k * max 0 (min iv.2 M - max iv.1 L) +
      endBonus L M iv.1 Rrad + endBonus L M iv.2 Rrad) =
    (pow2k * max 0 (min iv.2 H - max iv.1 M) +
      endBonus M H iv.1 Rrad + endBonus M H iv.2 Rrad) := by
  dsimp only
  have hnot : ¬ ((L < iv.1 ∧ iv.1 < H) ∨ (L < iv.2 ∧ iv.2 < H)) := by
    intro h; have ht := (isActIv_eq_true L H iv).mpr h; rw [hnact] at ht; cases ht
  have h1 : ¬ (L < iv.1 ∧ iv.1 < (L + H) / 2) := fun h ↦ hnot (Or.inl ⟨h.1, by linarith⟩)
  have h2 : ¬ (L < iv.2 ∧ iv.2 < (L + H) / 2) := fun h ↦ hnot (Or.inr ⟨h.1, by linarith⟩)
  have h3 : ¬ ((L + H) / 2 < iv.1 ∧ iv.1 < H) := fun h ↦ hnot (Or.inl ⟨by linarith, h.2⟩)
  have h4 : ¬ ((L + H) / 2 < iv.2 ∧ iv.2 < H) := fun h ↦ hnot (Or.inr ⟨by linarith, h.2⟩)
  rw [endBonus_neg h1, endBonus_neg h2, endBonus_neg h3, endBonus_neg h4, add_zero, add_zero,
    add_zero, add_zero]
  congr 1
  rcases le_or_gt iv.2 L with hleL | hgtL
  · have ha : min iv.2 ((L + H) / 2) - max iv.1 L ≤ 0 := by
      linarith [min_le_left iv.2 ((L + H) / 2), le_max_right iv.1 L]
    have hb : min iv.2 H - max iv.1 ((L + H) / 2) ≤ 0 := by
      linarith [min_le_left iv.2 H, le_max_right iv.1 ((L + H) / 2)]
    rw [max_eq_left ha, max_eq_left hb]
  · have hgeH : H ≤ iv.2 := by
      by_contra hlt; push Not at hlt; exact hnot (Or.inr ⟨hgtL, hlt⟩)
    rcases le_or_gt iv.1 L with haL | haGt
    · rw [min_eq_right (by linarith : (L + H) / 2 ≤ iv.2), max_eq_right haL,
        min_eq_right hgeH, max_eq_right (by linarith : iv.1 ≤ (L + H) / 2)]
      have heq : (L + H) / 2 - L = H - (L + H) / 2 := by ring
      rw [heq]
    · have haH : H ≤ iv.1 := by
        by_contra hlt; push Not at hlt; exact hnot (Or.inl ⟨haGt, hlt⟩)
      have ha : min iv.2 ((L + H) / 2) - max iv.1 L ≤ 0 := by
        linarith [min_le_right iv.2 ((L + H) / 2), le_max_left iv.1 L]
      have hb : min iv.2 H - max iv.1 ((L + H) / 2) ≤ 0 := by
        linarith [min_le_right iv.2 H, le_max_left iv.1 ((L + H) / 2)]
      rw [max_eq_left ha, max_eq_left hb]

private theorem intervalPsi_diff_eq_active (pow2k Rrad L H : ℝ) (hLH : L < H)
    (xs : List (ℝ × ℝ)) :
    let M := (L + H) / 2
    intervalPsi pow2k Rrad L M xs - intervalPsi pow2k Rrad M H xs =
      intervalPsi pow2k Rrad L M (xs.filter (isActIv L H)) -
      intervalPsi pow2k Rrad M H (xs.filter (isActIv L H)) := by
  induction xs with
  | nil => simp [intervalPsi]
  | cons iv rest ih =>
    dsimp only at ih ⊢
    cases hact : isActIv L H iv
    · simp only [List.filter_cons, hact, Bool.false_eq_true, ↓reduceIte, intervalPsi,
        List.map_cons, List.sum_cons] at ih ⊢
      have heq := intervalPsi_nonactive_eq pow2k Rrad L H hLH iv hact
      dsimp only at heq
      linarith
    · simp only [List.filter_cons, hact, ↓reduceIte, intervalPsi, List.map_cons, List.sum_cons]
        at ih ⊢
      linarith

private theorem filter_isActIv_sub (L' H' L H : ℝ) (hL : L ≤ L') (hH : H' ≤ H)
    (xs : List (ℝ × ℝ)) :
    (xs.filter (isActIv L H)).filter (isActIv L' H') = xs.filter (isActIv L' H') := by
  rw [List.filter_filter]
  refine List.filter_congr fun iv _ ↦ ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true, isActIv_eq_true, isActIv_eq_true]
  constructor
  · exact fun h ↦ h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨lt_of_le_of_lt hL a, lt_of_lt_of_le b hH⟩
    · exact Or.inr ⟨lt_of_le_of_lt hL a, lt_of_lt_of_le b hH⟩

private theorem eval_activeFilterM (L H : ℝ) (xs : List (ℝ × ℝ)) :
    (activeFilterM (Q := Q) L H xs).eval (RealOp.honest inp) = xs.filter (isActIv L H) := by
  classical
  induction xs with
  | nil => simp [activeFilterM]
  | cons iv rest ih =>
    simp only [activeFilterM, hasEndpointInM, FreeM.eval_bind, eval_rLt, ih, List.filter_cons]
    by_cases h : (L < iv.1 ∧ iv.1 < H) ∨ (L < iv.2 ∧ iv.2 < H)
    · have hact : isActIv L H iv = true := (isActIv_eq_true L H iv).mpr h
      have hb : ((decide (L < iv.1) && decide (iv.1 < H)) ||
        (decide (L < iv.2) && decide (iv.2 < H))) = true := by
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      simp [hact, hb]
    · have hact : isActIv L H iv = false := by
        cases hc : isActIv L H iv
        · rfl
        · exact (h ((isActIv_eq_true L H iv).mp hc)).elim
      have hb : ((decide (L < iv.1) && decide (iv.1 < H)) ||
        (decide (L < iv.2) && decide (iv.2 < H))) = false := by
        push Not at h
        by_cases h1 : L < iv.1
        · have h2 := h.1 h1
          by_cases h3 : L < iv.2
          · have h4 := h.2 h3; simp [h1, not_lt.mpr h2, h3, not_lt.mpr h4]
          · simp [h1, not_lt.mpr h2, h3]
        · by_cases h3 : L < iv.2
          · have h4 := h.2 h3; simp [h1, h3, not_lt.mpr h4]
          · simp [h1, h3]
      simp [hact, hb]

private theorem cost_activeFilterM (L H : ℝ) (xs : List (ℝ × ℝ)) :
    (activeFilterM (Q := Q) L H xs).countQueries (RealOp.honest inp) ≤ 5 * xs.length := by
  induction xs with
  | nil => simp [activeFilterM]
  | cons iv rest ih =>
    simp only [activeFilterM, hasEndpointInM, FreeM.countQueries_bind, cost_rStep, cost_rLt,
      List.length_cons]
    split_ifs <;> (simp only [FreeM.countQueries_pure, add_zero]; omega)

private theorem eval_intervalContribM (pow2k Rrad L H a b : ℝ) :
    (intervalContribM (Q := Q) pow2k Rrad L H a b).eval (RealOp.honest inp) =
      (pow2k * max 0 (min b H - max a L) +
        endBonus L H a Rrad + endBonus L H b Rrad,
       isActIv L H (a, b)) := by
  classical
  simp only [intervalContribM, hasEndpointInM, FreeM.eval_bind, eval_rOfNat, eval_rMax, eval_rMin,
    eval_rSub, eval_rMul, eval_rLt, FreeM.eval_pure, Nat.cast_zero]
  by_cases ha : L < a ∧ a < H <;> by_cases hb : L < b ∧ b < H
  · have hact : isActIv L H (a, b) = true := (isActIv_eq_true L H (a, b)).mpr (Or.inl ha)
    rw [endBonus_pos ha, endBonus_pos hb, hact]
    simp [ha.1, ha.2, hb.1, hb.2]
  · have hact : isActIv L H (a, b) = true := (isActIv_eq_true L H (a, b)).mpr (Or.inl ha)
    have hfb : (decide (L < b) && decide (b < H)) = false := by
      by_cases h1 : L < b
      · have h2 : ¬ b < H := fun h2 ↦ hb ⟨h1, h2⟩; simp [h1, h2]
      · simp [h1]
    rw [endBonus_pos ha, endBonus_neg hb, hact]
    simp [ha.1, ha.2, hfb]
  · have hact : isActIv L H (a, b) = true := (isActIv_eq_true L H (a, b)).mpr (Or.inr hb)
    have hfa : (decide (L < a) && decide (a < H)) = false := by
      by_cases h1 : L < a
      · have h2 : ¬ a < H := fun h2 ↦ ha ⟨h1, h2⟩; simp [h1, h2]
      · simp [h1]
    rw [endBonus_neg ha, endBonus_pos hb, hact]
    simp [hb.1, hb.2, hfa]
  · have hact : isActIv L H (a, b) = false := by
      cases hc : isActIv L H (a, b)
      · rfl
      · rcases (isActIv_eq_true L H (a, b)).mp hc with h | h
        · exact (ha h).elim
        · exact (hb h).elim
    have hfa : (decide (L < a) && decide (a < H)) = false := by
      by_cases h1 : L < a
      · have h2 : ¬ a < H := fun h2 ↦ ha ⟨h1, h2⟩; simp [h1, h2]
      · simp [h1]
    have hfb : (decide (L < b) && decide (b < H)) = false := by
      by_cases h1 : L < b
      · have h2 : ¬ b < H := fun h2 ↦ hb ⟨h1, h2⟩; simp [h1, h2]
      · simp [h1]
    rw [endBonus_neg ha, endBonus_neg hb, hact]
    simp [hfa, hfb]

private theorem cost_intervalContribM (pow2k Rrad L H a b : ℝ) :
    (intervalContribM (Q := Q) pow2k Rrad L H a b).countQueries (RealOp.honest inp) ≤ 12 := by
  simp only [intervalContribM, hasEndpointInM, FreeM.countQueries_bind, cost_rOfNat, cost_rMax,
    cost_rMin, cost_rSub, cost_rMul, cost_rLt, eval_rLt]
  split_ifs <;> simp

private theorem eval_evalHalvesM (pow2k Rrad L M H : ℝ) (A : List (ℝ × ℝ)) :
    (evalHalvesM (Q := Q) pow2k Rrad L M H A).eval (RealOp.honest inp) =
      (intervalPsi pow2k Rrad L M A, intervalPsi pow2k Rrad M H A,
       A.filter (isActIv L M), A.filter (isActIv M H)) := by
  induction A with
  | nil => simp [evalHalvesM, intervalPsi]
  | cons iv rest ih =>
    simp only [evalHalvesM, FreeM.eval_bind, eval_intervalContribM, ih, eval_rAdd,
      FreeM.eval_pure, intervalPsi, List.map_cons, List.sum_cons, List.filter_cons]

private theorem cost_evalHalvesM (pow2k Rrad L M H : ℝ) (A : List (ℝ × ℝ)) :
    (evalHalvesM (Q := Q) pow2k Rrad L M H A).countQueries (RealOp.honest inp) ≤
      27 * A.length + 1 := by
  induction A with
  | nil => simp [evalHalvesM]
  | cons iv rest ih =>
    simp only [evalHalvesM, FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rStep, cost_rAdd,
      List.length_cons, add_zero]
    have h1 := cost_intervalContribM inp pow2k Rrad L M iv.1 iv.2
    have h2 := cost_intervalContribM inp pow2k Rrad M H iv.1 iv.2
    omega

private theorem active_length_le_psi_div {pow2k Rrad L H : ℝ} (hp2 : 0 ≤ pow2k) (hR : 0 < Rrad)
    (xs : List (ℝ × ℝ)) :
    ((xs.filter (isActIv L H)).length : ℝ) * Rrad ≤ intervalPsi pow2k Rrad L H xs := by
  induction xs with
  | nil => simp [intervalPsi]
  | cons iv rest ih =>
    have hlen_nn : 0 ≤ pow2k * max 0 (min iv.2 H - max iv.1 L) :=
      mul_nonneg hp2 (le_max_left _ _)
    have h1_nn : 0 ≤ endBonus L H iv.1 Rrad := endBonus_nonneg hR.le
    have h2_nn : 0 ≤ endBonus L H iv.2 Rrad := endBonus_nonneg hR.le
    cases hact : isActIv L H iv
    · simp only [intervalPsi, List.map_cons, List.sum_cons, List.filter_cons, hact,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      linarith
    · simp only [intervalPsi, List.map_cons, List.sum_cons, List.filter_cons, hact, ↓reduceIte,
        List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ih ⊢
      have hor := (isActIv_eq_true L H iv).mp hact
      have hsum : Rrad ≤ endBonus L H iv.1 Rrad + endBonus L H iv.2 Rrad := by
        rcases hor with ha | hb
        · rw [endBonus_pos ha]; linarith
        · rw [endBonus_pos hb]; linarith
      linarith

private theorem hit_count_le_psi {pow2k Rrad L H : ℝ} (hp2 : 0 < pow2k) (hR : 0 < Rrad)
    (hLH : L < H) (hw : pow2k * (H - L) = Rrad) (xs : List (ℝ × ℝ)) :
    let ρ := (L + H) / 2
    ((xs.filter fun iv ↦ decide (iv.1 ≤ ρ ∧ ρ ≤ iv.2)).length : ℝ) *
        Rrad ≤
      intervalPsi pow2k Rrad L H xs := by
  classical
  induction xs with
  | nil => simp [intervalPsi]
  | cons iv rest ih =>
    dsimp only at ih ⊢
    have hlen_nn : 0 ≤ pow2k * max 0 (min iv.2 H - max iv.1 L) :=
      mul_nonneg hp2.le (le_max_left _ _)
    have he1_nn : 0 ≤ endBonus L H iv.1 Rrad := endBonus_nonneg hR.le
    have he2_nn : 0 ≤ endBonus L H iv.2 Rrad := endBonus_nonneg hR.le
    by_cases hhit : iv.1 ≤ (L + H) / 2 ∧ (L + H) / 2 ≤ iv.2
    · simp only [intervalPsi, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hhit,
        ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ih ⊢
      have hterm : Rrad ≤ pow2k * max 0 (min iv.2 H - max iv.1 L) +
          endBonus L H iv.1 Rrad + endBonus L H iv.2 Rrad := by
        by_cases ha : L < iv.1
        · have ha' : L < iv.1 ∧ iv.1 < H := ⟨ha, by linarith⟩
          rw [endBonus_pos ha']; linarith
        · by_cases hb : iv.2 < H
          · have hb' : L < iv.2 ∧ iv.2 < H := ⟨by linarith, hb⟩
            rw [endBonus_pos hb']; linarith
          · push Not at ha hb
            rw [min_eq_right hb, max_eq_right ha, max_eq_right (by linarith), hw]
            linarith
      linarith
    · simp only [intervalPsi, List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false hhit,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      linarith

private theorem dyadicHalveAuxM_spec_and_cost {pow2k Rrad : ℝ} (hp2 : 0 < pow2k) (hR : 0 < Rrad)
    (xs : List (ℝ × ℝ)) :
    ∀ rem L H A,
      L < H →
      A = xs.filter (isActIv L H) →
      let ρ := (dyadicHalveAuxM (Q := Q) pow2k Rrad rem L H A).eval (RealOp.honest inp)
      L < ρ ∧ ρ < H ∧
      (∃ L' H', L ≤ L' ∧ H' ≤ H ∧ L' < H' ∧ H' - L' = (H - L) / 2 ^ rem ∧
        ρ = (L' + H') / 2 ∧
        intervalPsi pow2k Rrad L' H' xs ≤ intervalPsi pow2k Rrad L H xs / 2 ^ rem) ∧
      ((dyadicHalveAuxM (Q := Q) pow2k Rrad rem L H A).countQueries (RealOp.honest inp) : ℝ) ≤
        27 * (A.length : ℝ) + 54 * (intervalPsi pow2k Rrad L H xs / Rrad) + 7 * (rem : ℝ) + 3 := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro L H A hLH _
    simp only [dyadicHalveAuxM, FreeM.eval_bind, eval_rAdd, eval_rOfNat, eval_rDiv,
      FreeM.countQueries_bind, cost_rAdd, cost_rOfNat, cost_rDiv, Nat.cast_ofNat, pow_zero,
      div_one, Nat.cast_zero, mul_zero, add_zero]
    have hpsi_nn : 0 ≤ intervalPsi pow2k Rrad L H xs := intervalPsi_nonneg hp2.le hR.le xs
    have hdiv_nn : 0 ≤ intervalPsi pow2k Rrad L H xs / Rrad := div_nonneg hpsi_nn hR.le
    refine ⟨by linarith, by linarith, ⟨L, H, le_rfl, le_rfl, hLH, rfl, rfl, le_rfl⟩, ?_⟩
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) A.length]
  | succ rem ih =>
    intro L H A hLH hA
    let M : ℝ := (L + H) / 2
    have hLM : L < M := by dsimp only [M]; linarith
    have hMH : M < H := by dsimp only [M]; linarith
    have hsplit := intervalPsi_split_le pow2k Rrad L M H hR.le hLM.le hMH.le xs
    have hdiff := intervalPsi_diff_eq_active pow2k Rrad L H hLH xs
    dsimp only at hdiff
    have hAL : A.filter (isActIv L M) = xs.filter (isActIv L M) := by
      rw [hA]; exact filter_isActIv_sub L M L H le_rfl hMH.le xs
    have hAR : A.filter (isActIv M H) = xs.filter (isActIv M H) := by
      rw [hA]; exact filter_isActIv_sub M H L H hLM.le le_rfl xs
    have hev_halves := eval_evalHalvesM inp pow2k Rrad L M H A
    have hcost_halves := cost_evalHalvesM inp pow2k Rrad L M H A
    have hcost_eq :
        (dyadicHalveAuxM (Q := Q) pow2k Rrad (rem + 1) L H A).countQueries (RealOp.honest inp) =
          1 + 1 + 1 + 1 + (evalHalvesM (Q := Q) pow2k Rrad L M H A).countQueries (RealOp.honest inp)
            + 1 + (if intervalPsi pow2k Rrad L M A ≤ intervalPsi pow2k Rrad M H A then
              (dyadicHalveAuxM (Q := Q) pow2k Rrad rem L M (A.filter (isActIv L M))).countQueries
                (RealOp.honest inp)
            else
              (dyadicHalveAuxM (Q := Q) pow2k Rrad rem M H (A.filter (isActIv M H))).countQueries
                (RealOp.honest inp)) := by
      dsimp only [dyadicHalveAuxM]
      rw [FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_bind, cost_rAdd, eval_rAdd,
        FreeM.countQueries_bind, cost_rOfNat, eval_rOfNat, Nat.cast_ofNat, FreeM.countQueries_bind,
        cost_rDiv, eval_rDiv, FreeM.countQueries_bind, hev_halves, FreeM.countQueries_bind,
        cost_rLe, eval_rLe]
      by_cases h : intervalPsi pow2k Rrad L M A ≤ intervalPsi pow2k Rrad M H A
      · simp [h, M]; omega
      · simp [h, M]; omega
    have heval_eq :
        (dyadicHalveAuxM (Q := Q) pow2k Rrad (rem + 1) L H A).eval (RealOp.honest inp) =
          if intervalPsi pow2k Rrad L M A ≤ intervalPsi pow2k Rrad M H A then
            (dyadicHalveAuxM (Q := Q) pow2k Rrad rem L M (A.filter (isActIv L M))).eval
              (RealOp.honest inp)
          else
            (dyadicHalveAuxM (Q := Q) pow2k Rrad rem M H (A.filter (isActIv M H))).eval
              (RealOp.honest inp) := by
      dsimp only [dyadicHalveAuxM]
      rw [FreeM.eval_bind, FreeM.eval_bind, eval_rAdd, FreeM.eval_bind, eval_rOfNat, Nat.cast_ofNat,
        FreeM.eval_bind, eval_rDiv, FreeM.eval_bind, hev_halves, FreeM.eval_bind, eval_rLe]
      by_cases h : intervalPsi pow2k Rrad L M A ≤ intervalPsi pow2k Rrad M H A
      · simp [h, M]
      · simp [h, M]
    by_cases hgoL : intervalPsi pow2k Rrad L M A ≤ intervalPsi pow2k Rrad M H A
    · have hpsiL_le : intervalPsi pow2k Rrad L M xs ≤ intervalPsi pow2k Rrad L H xs / 2 := by
        rw [hA] at hgoL; linarith
      obtain ⟨h1, h2, ⟨L', H', hL1, hH1, hLH', hw', hmid', hpsi'⟩, hcost_sub⟩ :=
        ih L M (A.filter (isActIv L M)) hLM hAL
      have hAL_bound : ((A.filter (isActIv L M)).length : ℝ) ≤
          intervalPsi pow2k Rrad L M xs / Rrad := by
        rw [hAL, le_div_iff₀ hR]
        exact active_length_le_psi_div hp2.le hR xs
      rw [heval_eq, ite_eq_left hgoL]
      refine ⟨h1, h2.trans hMH, ⟨L', H', hL1, hH1.trans hMH.le, hLH', ?_, hmid', ?_⟩, ?_⟩
      · rw [hw', pow_succ]; dsimp only [M]; ring
      · calc
          intervalPsi pow2k Rrad L' H' xs ≤ intervalPsi pow2k Rrad L M xs / 2 ^ rem := hpsi'
          _ ≤ (intervalPsi pow2k Rrad L H xs / 2) / 2 ^ rem :=
            div_le_div_of_nonneg_right hpsiL_le (pow_nonneg (by norm_num) rem)
          _ = intervalPsi pow2k Rrad L H xs / 2 ^ (rem + 1) := by rw [pow_succ]; ring
      · rw [hcost_eq, ite_eq_left hgoL]
        have hcost_hR : ((evalHalvesM (Q := Q) pow2k Rrad L M H A).countQueries
            (RealOp.honest inp) : ℝ) ≤ 27 * (A.length : ℝ) + 1 := by exact_mod_cast hcost_halves
        have hdiv_le : intervalPsi pow2k Rrad L M xs / Rrad ≤
            (intervalPsi pow2k Rrad L H xs / Rrad) / 2 := by
          have : (intervalPsi pow2k Rrad L H xs / Rrad) / 2 =
              (intervalPsi pow2k Rrad L H xs / 2) / Rrad := by ring
          rw [this]
          exact div_le_div_of_nonneg_right hpsiL_le hR.le
        push_cast
        linarith
    · have hpsiR_le : intervalPsi pow2k Rrad M H xs ≤ intervalPsi pow2k Rrad L H xs / 2 := by
        rw [hA] at hgoL; linarith
      obtain ⟨h1, h2, ⟨L', H', hL1, hH1, hLH', hw', hmid', hpsi'⟩, hcost_sub⟩ :=
        ih M H (A.filter (isActIv M H)) hMH hAR
      have hAR_bound : ((A.filter (isActIv M H)).length : ℝ) ≤
          intervalPsi pow2k Rrad M H xs / Rrad := by
        rw [hAR, le_div_iff₀ hR]
        exact active_length_le_psi_div hp2.le hR xs
      rw [heval_eq, ite_eq_right hgoL]
      refine ⟨hLM.trans h1, h2, ⟨L', H', hLM.le.trans hL1, hH1, hLH', ?_, hmid', ?_⟩, ?_⟩
      · rw [hw', pow_succ]; dsimp only [M]; ring
      · calc
          intervalPsi pow2k Rrad L' H' xs ≤ intervalPsi pow2k Rrad M H xs / 2 ^ rem := hpsi'
          _ ≤ (intervalPsi pow2k Rrad L H xs / 2) / 2 ^ rem :=
            div_le_div_of_nonneg_right hpsiR_le (pow_nonneg (by norm_num) rem)
          _ = intervalPsi pow2k Rrad L H xs / 2 ^ (rem + 1) := by rw [pow_succ]; ring
      · rw [hcost_eq, ite_eq_right hgoL]
        have hcost_hR : ((evalHalvesM (Q := Q) pow2k Rrad L M H A).countQueries
            (RealOp.honest inp) : ℝ) ≤ 27 * (A.length : ℝ) + 1 := by exact_mod_cast hcost_halves
        have hdiv_le : intervalPsi pow2k Rrad M H xs / Rrad ≤
            (intervalPsi pow2k Rrad L H xs / Rrad) / 2 := by
          have : (intervalPsi pow2k Rrad L H xs / Rrad) / 2 =
              (intervalPsi pow2k Rrad L H xs / 2) / Rrad := by ring
          rw [this]
          exact div_le_div_of_nonneg_right hpsiR_le hR.le
        push_cast
        linarith

private theorem eval_buildIntervalsM {n : ℕ} {d_fn : Fin n → Fin n → ℝ} {r_fn : Fin n → ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ} {radM : Fin n → RealM ℝ Q ℝ}
    (hd : ∀ u v, (distM u v).eval (RealOp.honest inp) = d_fn u v)
    (hr : ∀ v, (radM v).eval (RealOp.honest inp) = r_fn v) (i₀ : Fin n) (vs : List (Fin n)) :
    (buildIntervalsM distM radM i₀ vs).eval (RealOp.honest inp) =
      vs.map fun v ↦ (d_fn v i₀ - r_fn v, d_fn v i₀ + r_fn v) := by
  induction vs with
  | nil => simp [buildIntervalsM]
  | cons v rest ih => simp [buildIntervalsM, hd, hr, ih]

private theorem cost_buildIntervalsM {n Bd Br : ℕ} {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    {radM : Fin n → RealM ℝ Q ℝ}
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br) (i₀ : Fin n) (vs : List (Fin n)) :
    (buildIntervalsM distM radM i₀ vs).countQueries (RealOp.honest inp) ≤
      vs.length * (Bd + Br + 3) := by
  induction vs with
  | nil => simp [buildIntervalsM]
  | cons v rest ih =>
    simp only [buildIntervalsM, FreeM.countQueries_bind, FreeM.countQueries_pure, cost_rStep,
      cost_rSub, cost_rAdd, List.length_cons, add_zero]
    have h1 := hdB v i₀
    have h2 := hrB v
    nlinarith

private theorem initial_psi_bound {n d ply : ℕ} (hd : 1 ≤ d) (hply1 : 1 ≤ ply) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hdim : Module.finrank ℝ E = d) {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply)
    (i₀ : Fin n) {Rrad : ℝ} (hR : 0 < Rrad) {vs : List (Fin n)} (hnd : vs.Nodup)
    (hne : 1 ≤ vs.length) :
    let xs := vs.map fun v ↦ (dist (b v).center (b i₀).center - (b v).radius,
      dist (b v).center (b i₀).center + (b v).radius)
    intervalPsi (2 ^ dyadicSteps d vs.length : ℝ) Rrad Rrad (2 * Rrad) xs ≤
      (2 ^ dyadicSteps d vs.length : ℝ) * Rrad * geoSepAlpha d ply *
        (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  classical
  set p := vs.length
  set k := dyadicSteps d p
  set pow2k : ℝ := (2 ^ k : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1_ge : (1 : ℝ) ≤ (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    refine Real.one_le_rpow (by exact_mod_cast hne) ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hinv : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact hd1
    linarith
  have hpow2k_ge : (p : ℝ) ^ (1 / (d : ℝ)) ≤ pow2k := (two_pow_dyadicSteps_bounds hd hne).1
  have hlen_sum_eq :
      intervalPsi pow2k Rrad Rrad (2 * Rrad)
        (vs.map fun v ↦ (dist (b v).center (b i₀).center - (b v).radius,
          dist (b v).center (b i₀).center + (b v).radius)) ≤
      pow2k * (∑ v ∈ vs.toFinset,
        max 0 (min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
          max (dist (b v).center (b i₀).center - (b v).radius) Rrad)) +
      2 * (p : ℝ) * Rrad := by
    have haux : ∀ l : List (Fin n), l.Nodup →
        intervalPsi pow2k Rrad Rrad (2 * Rrad)
          (l.map fun v ↦ (dist (b v).center (b i₀).center - (b v).radius,
            dist (b v).center (b i₀).center + (b v).radius)) ≤
        pow2k * (∑ v ∈ l.toFinset,
          max 0 (min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
            max (dist (b v).center (b i₀).center - (b v).radius) Rrad)) +
        2 * (l.length : ℝ) * Rrad := by
      intro l hlnd
      induction l with
      | nil => simp [intervalPsi]
      | cons v rest ih =>
        obtain ⟨hv, hrt⟩ := List.nodup_cons.mp hlnd
        have ih' := ih hrt
        have hv_notin : v ∉ rest.toFinset := by simpa using hv
        simp only [intervalPsi, List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert hv_notin, List.length_cons, Nat.cast_add, Nat.cast_one] at ih' ⊢
        have h1 := endBonus_le (L := Rrad) (H := 2 * Rrad)
          (x := dist (b v).center (b i₀).center - (b v).radius) hR.le
        have h2 := endBonus_le (L := Rrad) (H := 2 * Rrad)
          (x := dist (b v).center (b i₀).center + (b v).radius) hR.le
        linarith
    exact haux vs hnd
  let Large := vs.toFinset.filter fun v ↦
    Rrad / 2 ≤ (b v).radius ∧ dist (b v).center (b i₀).center - (b v).radius ≤ 2 * Rrad
  let Small := vs.toFinset.filter fun v ↦
    (b v).radius < Rrad / 2 ∧ dist (b v).center (b i₀).center - (b v).radius ≤ 2 * Rrad
  have hsum_split :
      ∑ v ∈ vs.toFinset,
        max 0 (min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
          max (dist (b v).center (b i₀).center - (b v).radius) Rrad) ≤
      (Large.card : ℝ) * Rrad + 2 * ∑ v ∈ Small, (b v).radius := by
    have hpart : ∀ v ∈ vs.toFinset,
        max 0 (min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
          max (dist (b v).center (b i₀).center - (b v).radius) Rrad) ≤
        (if v ∈ Large then Rrad else 0) + (if v ∈ Small then 2 * (b v).radius else 0) := by
      intro v hv
      by_cases hhit : dist (b v).center (b i₀).center - (b v).radius ≤ 2 * Rrad
      · by_cases hbig : Rrad / 2 ≤ (b v).radius
        · have hvL : v ∈ Large := Finset.mem_filter.mpr ⟨hv, hbig, hhit⟩
          have hvS : v ∉ Small := fun h ↦ by linarith [(Finset.mem_filter.mp h).2.1]
          simp only [hvL, hvS, ↓reduceIte, add_zero]
          refine max_le hR.le ?_
          linarith [min_le_right (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad),
            le_max_right (dist (b v).center (b i₀).center - (b v).radius) Rrad]
        · push Not at hbig
          have hvS : v ∈ Small := Finset.mem_filter.mpr ⟨hv, hbig, hhit⟩
          have hvL : v ∉ Large := fun h ↦ by linarith [(Finset.mem_filter.mp h).2.1]
          simp only [hvL, hvS, ↓reduceIte, zero_add]
          refine max_le (by linarith [(b v).nonneg]) ?_
          linarith [min_le_left (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad),
            le_max_left (dist (b v).center (b i₀).center - (b v).radius) Rrad]
      · have hzero : min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
            max (dist (b v).center (b i₀).center - (b v).radius) Rrad ≤ 0 := by
          linarith [min_le_right (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad),
            le_max_left (dist (b v).center (b i₀).center - (b v).radius) Rrad]
        rw [max_eq_left hzero]
        have h1 : 0 ≤ if v ∈ Large then Rrad else 0 := by split_ifs <;> linarith
        have h2 : 0 ≤ if v ∈ Small then 2 * (b v).radius else 0 := by
          split_ifs <;> linarith [(b v).nonneg]
        linarith
    calc
      ∑ v ∈ vs.toFinset,
          max 0 (min (dist (b v).center (b i₀).center + (b v).radius) (2 * Rrad) -
            max (dist (b v).center (b i₀).center - (b v).radius) Rrad)
          ≤ ∑ v ∈ vs.toFinset,
              ((if v ∈ Large then Rrad else 0) + (if v ∈ Small then 2 * (b v).radius else 0)) :=
            Finset.sum_le_sum hpart
      _ = (∑ v ∈ vs.toFinset, if v ∈ Large then Rrad else 0) +
            (∑ v ∈ vs.toFinset, if v ∈ Small then 2 * (b v).radius else 0) :=
            Finset.sum_add_distrib
      _ = (Large.card : ℝ) * Rrad + 2 * ∑ v ∈ Small, (b v).radius := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ← Finset.mul_sum]
  have hL_bd : (Large.card : ℝ) ≤ (60 ^ d * ply : ℝ) := by
    have h := large_ball_card_le hply (b i₀).center hR vs.toFinset
    rw [hdim] at h
    exact_mod_cast h
  have hS_bd : ∑ v ∈ Small, (b v).radius ≤ 3 * (ply : ℝ) * Rrad * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have h := small_ball_radius_sum_le hply hply1 (b i₀).center hR vs.toFinset
    rw [hdim, List.toFinset_card_of_nodup hnd] at h
    exact h
  have hp_eq : (p : ℝ) = (p : ℝ) ^ (1 / (d : ℝ)) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
  have h2p : 2 * (p : ℝ) * Rrad ≤ pow2k * Rrad * 2 * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have h1 : (p : ℝ) ≤ pow2k * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      conv_lhs => rw [hp_eq]
      exact mul_le_mul_of_nonneg_right hpow2k_ge (Real.rpow_nonneg hp_pos.le _)
    have h2 := mul_le_mul_of_nonneg_right h1 hR.le
    linarith
  have hpow2k_nn : 0 ≤ pow2k := by positivity
  have hPhi_bd :
      (Large.card : ℝ) * Rrad + 2 * ∑ v ∈ Small, (b v).radius ≤
        Rrad * ((60 ^ d * ply : ℝ) + 6 * (ply : ℝ)) * (p : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hL1 : (Large.card : ℝ) * Rrad ≤ (60 ^ d * ply : ℝ) * Rrad :=
      mul_le_mul_of_nonneg_right hL_bd hR.le
    have hL2 : (60 ^ d * ply : ℝ) * Rrad ≤
        (60 ^ d * ply : ℝ) * Rrad * (p : ℝ) ^ (1 - 1 / (d : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hp1_ge
    linarith
  have hPhi_mul := mul_le_mul_of_nonneg_left (hsum_split.trans hPhi_bd) hpow2k_nn
  unfold geoSepAlpha
  have hcast : ((60 ^ d * ply + 6 * ply + 2 : ℕ) : ℝ) =
      (60 ^ d * ply : ℝ) + 6 * (ply : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  linarith

private theorem eval_partitionBallsM {n : ℕ} {d_fn : Fin n → Fin n → ℝ} {r_fn : Fin n → ℝ}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ} {radM : Fin n → RealM ℝ Q ℝ}
    (hd : ∀ u v, (distM u v).eval (RealOp.honest inp) = d_fn u v)
    (hr : ∀ v, (radM v).eval (RealOp.honest inp) = r_fn v) (i₀ : Fin n) (ρ : ℝ)
    (vs : List (Fin n)) :
    (partitionBallsM distM radM i₀ ρ vs).eval (RealOp.honest inp) =
      (vs.filter fun v ↦ decide (d_fn v i₀ + r_fn v < ρ),
       vs.filter fun v ↦
         decide (¬ (d_fn v i₀ + r_fn v < ρ) ∧ ρ < d_fn v i₀ - r_fn v),
       vs.filter fun v ↦
         decide (¬ (d_fn v i₀ + r_fn v < ρ) ∧ ¬ (ρ < d_fn v i₀ - r_fn v))) := by
  classical
  induction vs with
  | nil => simp [partitionBallsM]
  | cons v rest ih =>
    simp only [partitionBallsM, FreeM.eval_bind, hd, hr, eval_rAdd, eval_rLt, ih, List.filter_cons]
    by_cases h1 : d_fn v i₀ + r_fn v < ρ
    · simp [h1]
    · by_cases h2 : ρ < d_fn v i₀ - r_fn v
      · simp [h1, h2]
      · simp [h1, h2]

private theorem cost_partitionBallsM {n Bd Br : ℕ} {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    {radM : Fin n → RealM ℝ Q ℝ}
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br) (i₀ : Fin n) (ρ : ℝ)
    (vs : List (Fin n)) :
    (partitionBallsM distM radM i₀ ρ vs).countQueries (RealOp.honest inp) ≤
      vs.length * (Bd + Br + 5) := by
  induction vs with
  | nil => simp [partitionBallsM]
  | cons v rest ih =>
    simp only [partitionBallsM, FreeM.countQueries_bind, cost_rStep, cost_rAdd, eval_rAdd,
      cost_rLt, List.length_cons]
    have h1 := hdB v i₀
    have h2 := hrB v
    cases (rLt (Q := Q) ((distM v i₀).eval (RealOp.honest inp) + (radM v).eval (RealOp.honest inp))
      ρ).eval (RealOp.honest inp)
    · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_bind, cost_rSub, eval_rSub,
        cost_rLt]
      cases (rLt (Q := Q) ρ ((distM v i₀).eval (RealOp.honest inp) -
        (radM v).eval (RealOp.honest inp))).eval (RealOp.honest inp)
      · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_pure, add_zero]; nlinarith
      · simp only [↓reduceIte, FreeM.countQueries_pure, add_zero]; nlinarith
    · simp only [↓reduceIte, FreeM.countQueries_pure, add_zero]; nlinarith

private theorem geoSepStepM_box_and_pivot {n d ply : ℕ} (hd : 1 ≤ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply) (hpos : ∀ i, 0 < (b i).radius)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (v0 : Fin n) {vs : List (Fin n)} (hnd : vs.Nodup) (hbig : 2 * ply < vs.length) :
    let qbox := (findQuantileBoxM d coordM v0 vs).eval (RealOp.honest inp)
    let pivRes := (findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).eval
      (RealOp.honest inp)
    0 < pivRes.2 ∧
    vs.length ≤ 2 * CS.gridK ^ d *
      (vs.toFinset.filter fun v ↦ dist (b v).center (b pivRes.1).center ≤ pivRes.2).card ∧
    vs.length / (4 * d) + 1 ≤
      (vs.toFinset.filter fun v ↦ 2 * pivRes.2 < dist (b v).center (b pivRes.1).center).card := by
  classical
  have _ : FiniteDimensional ℝ E := CS.finiteDimensional
  have _ : Nontrivial E := CS.nontrivial hd
  have hne : 1 ≤ vs.length := by omega
  have hqbox := eval_findQuantileBoxM inp hd hc v0 hnd hne
  set qbox := (findQuantileBoxM d coordM v0 vs).eval (RealOp.honest inp)
  obtain ⟨hlo_le_hi, hw_le, ⟨aStar, haStar⟩, hq_cnt⟩ := hqbox
  let Bbox := vs.toFinset.filter fun v ↦
    ∀ a : Fin d, qbox.1[a.val] ≤ CS.equiv (b v).center a ∧
      CS.equiv (b v).center a ≤ qbox.2.1[a.val]
  have hbox_card : vs.length ≤ 2 * Bbox.card := by
    have hout_sub : vs.toFinset \ Bbox ⊆ Finset.univ.biUnion fun a : Fin d ↦
        (vs.toFinset.filter fun v ↦ CS.equiv (b v).center a < qbox.1[a.val]) ∪
        (vs.toFinset.filter fun v ↦ qbox.2.1[a.val] < CS.equiv (b v).center a) := by
      intro v hv
      obtain ⟨hv_vs, hv_not⟩ := Finset.mem_sdiff.mp hv
      have hnot : ¬ ∀ a : Fin d, qbox.1[a.val] ≤ CS.equiv (b v).center a ∧
          CS.equiv (b v).center a ≤ qbox.2.1[a.val] :=
        fun hall ↦ hv_not (Finset.mem_filter.mpr ⟨hv_vs, hall⟩)
      push Not at hnot
      obtain ⟨a, ha⟩ := hnot
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
      by_cases h1 : CS.equiv (b v).center a < qbox.1[a.val]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_vs, h1⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hv_vs, ha (not_lt.mp h1)⟩)
    have hout_le : (vs.toFinset \ Bbox).card ≤ vs.length / 2 := by
      calc
        (vs.toFinset \ Bbox).card
            ≤ (Finset.univ.biUnion fun a : Fin d ↦
                (vs.toFinset.filter fun v ↦ CS.equiv (b v).center a < qbox.1[a.val]) ∪
                (vs.toFinset.filter fun v ↦ qbox.2.1[a.val] < CS.equiv (b v).center a)).card :=
              Finset.card_le_card hout_sub
        _ ≤ ∑ a : Fin d, ((vs.toFinset.filter fun v ↦ CS.equiv (b v).center a < qbox.1[a.val]) ∪
              (vs.toFinset.filter fun v ↦ qbox.2.1[a.val] < CS.equiv (b v).center a)).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ a : Fin d,
          ((vs.toFinset.filter fun v ↦ CS.equiv (b v).center a < qbox.1[a.val]).card
              + (vs.toFinset.filter fun v ↦ qbox.2.1[a.val] < CS.equiv (b v).center a).card) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_union_le _ _
        _ ≤ ∑ _a : Fin d, (vs.length / (4 * d) + vs.length / (4 * d)) :=
              Finset.sum_le_sum fun a _ ↦ Nat.add_le_add (hq_cnt a).1 (hq_cnt a).2.1
        _ = d * (2 * (vs.length / (4 * d))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ ≤ vs.length / 2 := by
              have hmul : 4 * d * (vs.length / (4 * d)) ≤ vs.length :=
                Nat.mul_div_le vs.length (4 * d)
              have h2 : 2 * (d * (2 * (vs.length / (4 * d)))) =
                  4 * d * (vs.length / (4 * d)) := by ring
              omega
    have hsub_box : Bbox ⊆ vs.toFinset := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub_box
    rw [List.toFinset_card_of_nodup hnd] at hsdiff
    omega
  have hW_pos : 0 < qbox.2.2 := by
    have hW_nn : 0 ≤ qbox.2.2 := by linarith [hlo_le_hi aStar, haStar]
    by_contra hle0
    have hW0 : qbox.2.2 = 0 := le_antisymm (not_lt.mp hle0) hW_nn
    let x₀ : E := CS.equiv.symm (fun a ↦ qbox.1[a.val])
    have hbox_sub : Bbox ⊆ Finset.univ.filter fun v ↦ (b v).contains x₀ := by
      intro v hv
      have hv_box := (Finset.mem_filter.mp hv).2
      have hceq : (b v).center = x₀ := by
        apply CS.equiv.injective
        funext a
        have h1 := hv_box a
        have h2 := hw_le a
        have heq : CS.equiv (b v).center a = qbox.1[a.val] := by linarith
        simpa [x₀] using heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rw [MetricBall.contains_iff, hceq, dist_self]
      exact hpos v
    have hp := hasBoundedPly_iff.mp (ballPly_le_iff.mp hply) x₀
    rw [ballPlyAt_eq] at hp
    have heq : ({v : Fin n | (b v).contains x₀} : Set (Fin n)) =
        ((Finset.univ.filter fun v ↦ (b v).contains x₀ : Finset (Fin n)) : Set (Fin n)) := by
      ext v; simp
    rw [heq, Set.ncard_coe_finset] at hp
    have hle_ply : Bbox.card ≤ ply := (Finset.card_le_card hbox_sub).trans hp
    omega
  have hpiv_spec := eval_findDensePivotM inp CS hc v0 qbox.1 qbox.2.1 hW_pos hw_le hnd hbox_card
  set pivRes := (findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).eval
    (RealOp.honest inp)
  obtain ⟨hR_eq, hR_pos, hpiv_ne⟩ := hpiv_spec
  obtain ⟨_, hin_card⟩ := hpiv_ne hne
  set piv := pivRes.1
  set Rrad := pivRes.2
  have hout_card : vs.length / (4 * d) + 1 ≤ (vs.toFinset.filter fun v ↦
      2 * Rrad < dist (b v).center (b piv).center).card := by
    have hrad_lt : (CS.ML : ℝ) * (2 * Rrad) < qbox.2.2 / 2 := by
      rw [hR_eq, CoordSpace.gridK_eq]
      have hML_pos : (0 : ℝ) < (CS.ML : ℝ) := Nat.cast_pos.mpr (by have := CS.hML; omega)
      have hMU_pos : (0 : ℝ) < (CS.MU : ℝ) := Nat.cast_pos.mpr (by have := CS.hMU; omega)
      have heq : (CS.ML : ℝ) * (2 * ((CS.MU : ℝ) * (qbox.2.2 / ((5 * CS.ML * CS.MU : ℕ) : ℝ)))) =
          (2 / 5 : ℝ) * qbox.2.2 := by
        push_cast
        field_simp [hML_pos.ne', hMU_pos.ne']
      linarith
    by_cases hmid : CS.equiv (b piv).center aStar < (qbox.1[aStar.val] + qbox.2.1[aStar.val]) / 2
    · have hsub : (vs.toFinset.filter fun v ↦ qbox.2.1[aStar.val] ≤ CS.equiv (b v).center aStar) ⊆
          (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center) := by
        intro v hv
        obtain ⟨hv_vs, hv_ge⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨hv_vs, ?_⟩
        have hlow := CS.hLower ((b v).center - (b piv).center) aStar
        rw [map_sub, Pi.sub_apply, ← dist_eq_norm] at hlow
        have hdiff : qbox.2.2 / 2 < CS.equiv (b v).center aStar - CS.equiv (b piv).center aStar :=
          by linarith [haStar]
        have habs : qbox.2.2 / 2 < |CS.equiv (b v).center aStar -
          CS.equiv (b piv).center aStar| :=
          hdiff.trans_le (le_abs_self _)
        have hML_pos : (0 : ℝ) < (CS.ML : ℝ) := Nat.cast_pos.mpr (by have := CS.hML; omega)
        nlinarith
      exact (hq_cnt aStar).2.2.2.trans (Finset.card_le_card hsub)
    · push Not at hmid
      have hsub : (vs.toFinset.filter fun v ↦ CS.equiv (b v).center aStar ≤ qbox.1[aStar.val]) ⊆
          (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center) := by
        intro v hv
        obtain ⟨hv_vs, hv_le⟩ := Finset.mem_filter.mp hv
        refine Finset.mem_filter.mpr ⟨hv_vs, ?_⟩
        have hlow := CS.hLower ((b v).center - (b piv).center) aStar
        rw [map_sub, Pi.sub_apply, ← dist_eq_norm] at hlow
        have hdiff : qbox.2.2 / 2 ≤ CS.equiv (b piv).center aStar - CS.equiv (b v).center aStar :=
          by linarith [haStar]
        have habs : qbox.2.2 / 2 ≤
          |CS.equiv (b v).center aStar - CS.equiv (b piv).center aStar| :=
          by rw [abs_sub_comm]; exact hdiff.trans (le_abs_self _)
        have hML_pos : (0 : ℝ) < (CS.ML : ℝ) := Nat.cast_pos.mpr (by have := CS.hML; omega)
        nlinarith
      exact (hq_cnt aStar).2.2.1.trans (Finset.card_le_card hsub)
  exact ⟨hR_pos, hin_card, hout_card⟩

/-- Full specification and linear query cost of `geoSepStepM` for any positive-radius bounded-ply
ball system in a `d`-dimensional normed space with coordinate frame `CS` (`1 ≤ d`,
`vs.length > 2 * ply`). -/
theorem geoSepStepM_spec_and_cost {n d ply Bc Bd Br : ℕ} (hd : 1 ≤ d) (hply1 : 1 ≤ ply)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply) (hpos : ∀ i, 0 < (b i).radius)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br)
    {vs : List (Fin n)} (hnd : vs.Nodup) (hbig : 2 * ply < vs.length) :
    let res := (geoSepStepM CS.gridK CS.MU coordM distM radM vs).eval (RealOp.honest inp)
    res.1.Nodup ∧ res.2.1.Nodup ∧ res.2.2.Nodup ∧
    Disjoint res.1.toFinset res.2.1.toFinset ∧
    Disjoint res.1.toFinset res.2.2.toFinset ∧
    Disjoint res.2.1.toFinset res.2.2.toFinset ∧
    res.1.toFinset ∪ res.2.1.toFinset ∪ res.2.2.toFinset = vs.toFinset ∧
    (∀ u ∈ res.1, ∀ v ∈ res.2.1, ¬ (ballIntersectionGraph b).Adj u v) ∧
    (res.1.length : ℝ) ≤ geoSepBalance d CS.gridK * (vs.length : ℝ) ∧
    (res.2.1.length : ℝ) ≤ geoSepBalance d CS.gridK * (vs.length : ℝ) ∧
    (res.2.2.length : ℝ) ≤ geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
    ((geoSepStepM CS.gridK CS.MU coordM distM radM vs).countQueries (RealOp.honest inp) : ℝ) ≤
      geoSepStepConst d CS.gridK ply Bc Bd Br * (vs.length : ℝ) := by
  classical
  have _ : FiniteDimensional ℝ E := CS.finiteDimensional
  have _ : Nontrivial E := CS.nontrivial hd
  have hdim : Module.finrank ℝ E = d := CS.finrank_eq
  obtain ⟨v0, rest, hvs⟩ : ∃ v0 rest, vs = v0 :: rest := by
    cases vs with
    | nil => simp at hbig
    | cons v0 rest => exact ⟨v0, rest, rfl⟩
  suffices h : _ by exact h
  · have hne : 1 ≤ vs.length := by omega
    have hK5 : 5 ≤ CS.gridK := CS.five_le_gridK
    set qbox := (findQuantileBoxM d coordM v0 vs).eval (RealOp.honest inp)
    set pivRes := (findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).eval
      (RealOp.honest inp)
    obtain ⟨hR_pos, hin_card, hout_card⟩ :=
      geoSepStepM_box_and_pivot inp hd CS hply hpos hc v0 hnd hbig
    set piv := pivRes.1
    set Rrad := pivRes.2
    set k := dyadicSteps d vs.length
    set pow2k : ℝ := (2 ^ k : ℝ)
    have hp2_pos : 0 < pow2k := by positivity
    set ivs := vs.map fun v ↦ (dist (b v).center (b piv).center - (b v).radius,
      dist (b v).center (b piv).center + (b v).radius)
    have hpsi0 := initial_psi_bound hd hply1 hdim hply piv hR_pos hnd hne
    have hdyad := dyadicHalveAuxM_spec_and_cost inp hp2_pos hR_pos ivs k Rrad (2 * Rrad)
      (ivs.filter (isActIv Rrad (2 * Rrad))) (by linarith) rfl
    have hcut_eq : (dyadicShellCutM d distM radM piv Rrad vs).eval (RealOp.honest inp) =
        (dyadicHalveAuxM (Q := Q) pow2k Rrad k Rrad (2 * Rrad)
          (ivs.filter (isActIv Rrad (2 * Rrad)))).eval (RealOp.honest inp) := by
      simp [dyadicShellCutM, eval_buildIntervalsM inp hd_ev hr_ev, eval_activeFilterM, ivs, k,
        pow2k]
    set ρ := (dyadicShellCutM d distM radM piv Rrad vs).eval (RealOp.honest inp)
    have hρ_lo : Rrad < ρ := by rw [← hcut_eq] at hdyad; exact hdyad.1
    have hρ_hi : ρ < 2 * Rrad := by rw [← hcut_eq] at hdyad; exact hdyad.2.1
    obtain ⟨L', H', _, _, hLH', hw', hmid', hpsi'⟩ := hdyad.2.2.1
    have hρ_mid : ρ = (L' + H') / 2 := by rw [hcut_eq]; exact hmid'
    have hpart_ev := eval_partitionBallsM inp hd_ev hr_ev piv ρ vs
    have hbody : geoSepStepM CS.gridK CS.MU coordM distM radM vs =
        (findQuantileBoxM d coordM v0 vs >>= fun q ↦
         findDensePivotM CS.gridK CS.MU coordM v0 q.1 q.2.2 vs >>= fun pr ↦
         dyadicShellCutM d distM radM pr.1 pr.2 vs >>= fun r ↦
         partitionBallsM distM radM pr.1 r vs) := by
      rw [hvs]; rfl
    have hstep_ev : (geoSepStepM CS.gridK CS.MU coordM distM radM vs).eval (RealOp.honest inp) =
        (partitionBallsM distM radM piv ρ vs).eval (RealOp.honest inp) := by
      rw [hbody, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_bind]
    set Llist := vs.filter fun v ↦ decide (dist (b v).center (b piv).center + (b v).radius < ρ)
    set Rlist := vs.filter fun v ↦ decide (¬ (dist (b v).center (b piv).center + (b v).radius < ρ) ∧
      ρ < dist (b v).center (b piv).center - (b v).radius)
    set Slist := vs.filter fun v ↦ decide (¬ (dist (b v).center (b piv).center + (b v).radius < ρ) ∧
      ¬ (ρ < dist (b v).center (b piv).center - (b v).radius))
    have hres_eq : (geoSepStepM CS.gridK CS.MU coordM distM radM vs).eval (RealOp.honest inp) =
        (Llist, Rlist, Slist) := by rw [hstep_ev, hpart_ev]
    rw [hres_eq]
    dsimp only
    have hL_nd : Llist.Nodup := hnd.filter _
    have hR_nd : Rlist.Nodup := hnd.filter _
    have hS_nd : Slist.Nodup := hnd.filter _
    have hLR : Disjoint Llist.toFinset Rlist.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvL hvR
      simp only [Llist, Rlist, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hvL hvR
      exact hvR.2.1 hvL.2
    have hLS : Disjoint Llist.toFinset Slist.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvL hvS
      simp only [Llist, Slist, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hvL hvS
      exact hvS.2.1 hvL.2
    have hRS : Disjoint Rlist.toFinset Slist.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvR hvS
      simp only [Rlist, Slist, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hvR hvS
      exact hvS.2.2 hvR.2.2
    have hunion : Llist.toFinset ∪ Rlist.toFinset ∪ Slist.toFinset = vs.toFinset := by
      ext v
      simp only [Finset.mem_union, Llist, Rlist, Slist, List.mem_toFinset, List.mem_filter,
        decide_eq_true_iff]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hv
        by_cases h1 : dist (b v).center (b piv).center + (b v).radius < ρ
        · exact Or.inl (Or.inl ⟨hv, h1⟩)
        · by_cases h2 : ρ < dist (b v).center (b piv).center - (b v).radius
          · exact Or.inl (Or.inr ⟨hv, h1, h2⟩)
          · exact Or.inr ⟨hv, h1, h2⟩
    have hno_edge : ∀ u ∈ Llist, ∀ v ∈ Rlist, ¬ (ballIntersectionGraph b).Adj u v := by
      intro u hu v hv hadj
      simp only [Llist, Rlist, List.mem_filter, decide_eq_true_iff] at hu hv
      have hdist := (ballIntersectionGraph_adj.mp hadj).2
      have htri : dist (b v).center (b piv).center ≤
          dist (b u).center (b v).center + dist (b u).center (b piv).center := by
        rw [dist_comm (b u).center (b v).center]
        exact dist_triangle (b v).center (b u).center (b piv).center
      linarith
    have hL_bal : (Llist.length : ℝ) ≤ geoSepBalance d CS.gridK * (vs.length : ℝ) := by
      have hdisj_out : Disjoint Llist.toFinset
          (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center) := by
        rw [Finset.disjoint_left]
        intro v hvL hvO
        simp only [Llist, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hvL
        have hgt := (Finset.mem_filter.mp hvO).2
        linarith [(b v).nonneg]
      have hsub_u : Llist.toFinset ∪
          (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center) ⊆
          vs.toFinset := by
        refine Finset.union_subset ?_ (Finset.filter_subset _ _)
        intro v hv; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
      have hsum_le : Llist.length +
          (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card ≤
          vs.length := by
        have h1 := Finset.card_le_card hsub_u
        rw [Finset.card_union_of_disjoint hdisj_out, List.toFinset_card_of_nodup hL_nd,
          List.toFinset_card_of_nodup hnd] at h1
        exact h1
      have h2d : 2 * d ≤ CS.gridK ^ d := two_mul_le_pow hK5 hd
      have hdiv : vs.length < 4 * d * (vs.length / (4 * d) + 1) := by
        have h1 := Nat.lt_div_mul_add (a := vs.length) (b := 4 * d) (by omega)
        have h2 : vs.length / (4 * d) * (4 * d) + 4 * d = 4 * d * (vs.length / (4 * d) + 1) := by
          ring
        omega
      have hKd_pos : (0 : ℝ) < 2 * (CS.gridK : ℝ) ^ d := by positivity
      have hle_out : (vs.length : ℝ) ≤ (2 * (CS.gridK : ℝ) ^ d) *
          ((vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card : ℝ) := by
        have hnat : vs.length ≤ 2 * CS.gridK ^ d *
            (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card := by
          have h1 : 4 * d ≤ 2 * CS.gridK ^ d := by omega
          calc
            vs.length ≤ 4 * d * (vs.length / (4 * d) + 1) := hdiv.le
            _ ≤ 2 * CS.gridK ^ d * (vs.length / (4 * d) + 1) := Nat.mul_le_mul_right _ h1
            _ ≤ 2 * CS.gridK ^ d *
                (vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card :=
              Nat.mul_le_mul_left _ hout_card
        exact_mod_cast hnat
      have hsumR : (Llist.length : ℝ) +
          ((vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card : ℝ) ≤
          (vs.length : ℝ) := by exact_mod_cast hsum_le
      have hfrac : (vs.length : ℝ) / (2 * (CS.gridK : ℝ) ^ d) ≤
          ((vs.toFinset.filter fun v ↦ 2 * Rrad < dist (b v).center (b piv).center).card : ℝ) :=
        (div_le_iff₀ hKd_pos).mpr (by linarith)
      unfold geoSepBalance
      have : (1 - 1 / (2 * (CS.gridK : ℝ) ^ d)) * (vs.length : ℝ) =
          (vs.length : ℝ) - (vs.length : ℝ) / (2 * (CS.gridK : ℝ) ^ d) := by ring
      linarith
    have hR_bal : (Rlist.length : ℝ) ≤ geoSepBalance d CS.gridK * (vs.length : ℝ) := by
      have hdisj_in : Disjoint Rlist.toFinset
          (vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad) := by
        rw [Finset.disjoint_left]
        intro v hvR hvI
        simp only [Rlist, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at hvR
        have hle := (Finset.mem_filter.mp hvI).2
        linarith [(b v).nonneg]
      have hsub_u : Rlist.toFinset ∪
          (vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad) ⊆
          vs.toFinset := by
        refine Finset.union_subset ?_ (Finset.filter_subset _ _)
        intro v hv; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
      have hsum_le : Rlist.length +
          (vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad).card ≤
          vs.length := by
        have h1 := Finset.card_le_card hsub_u
        rw [Finset.card_union_of_disjoint hdisj_in, List.toFinset_card_of_nodup hR_nd,
          List.toFinset_card_of_nodup hnd] at h1
        exact h1
      have hKd_pos : (0 : ℝ) < 2 * (CS.gridK : ℝ) ^ d := by positivity
      have hle_in : (vs.length : ℝ) ≤ (2 * (CS.gridK : ℝ) ^ d) *
          ((vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad).card : ℝ) := by
        exact_mod_cast hin_card
      have hsumR : (Rlist.length : ℝ) +
          ((vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad).card : ℝ) ≤
          (vs.length : ℝ) := by exact_mod_cast hsum_le
      have hfrac : (vs.length : ℝ) / (2 * (CS.gridK : ℝ) ^ d) ≤
          ((vs.toFinset.filter fun v ↦ dist (b v).center (b piv).center ≤ Rrad).card : ℝ) :=
        (div_le_iff₀ hKd_pos).mpr (by linarith)
      unfold geoSepBalance
      have : (1 - 1 / (2 * (CS.gridK : ℝ) ^ d)) * (vs.length : ℝ) =
          (vs.length : ℝ) - (vs.length : ℝ) / (2 * (CS.gridK : ℝ) ^ d) := by ring
      linarith
    have hS_bd : (Slist.length : ℝ) ≤ geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have hw_eq : pow2k * (H' - L') = Rrad := by
        rw [hw']
        have h1 : 2 * Rrad - Rrad = Rrad := by ring
        rw [h1]
        change (2 ^ k : ℝ) * (Rrad / (2 ^ k : ℝ)) = Rrad
        exact mul_div_cancel₀ Rrad (by positivity)
      have hhit_le := hit_count_le_psi hp2_pos hR_pos hLH' hw_eq ivs
      dsimp only at hhit_le
      rw [← hρ_mid] at hhit_le
      have hS_eq : Slist.length =
          (ivs.filter fun iv ↦ decide (iv.1 ≤ ρ ∧ ρ ≤ iv.2)).length := by
        have hmap : ivs.filter (fun iv ↦ decide (iv.1 ≤ ρ ∧ ρ ≤ iv.2)) =
            (vs.filter fun v ↦ decide (dist (b v).center (b piv).center - (b v).radius ≤ ρ ∧
              ρ ≤ dist (b v).center (b piv).center + (b v).radius)).map
              (fun v ↦ (dist (b v).center (b piv).center - (b v).radius,
                dist (b v).center (b piv).center + (b v).radius)) := by
          simp [ivs, List.filter_map, Function.comp_def]
        rw [hmap, List.length_map]
        congr 1
        refine List.filter_congr fun v _ ↦ ?_
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_iff, not_lt]
        tauto
      rw [← hS_eq] at hhit_le
      have hpsi_final : intervalPsi pow2k Rrad L' H' ivs ≤
          Rrad * geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right hpsi0 hp2_pos.le
        have hsimp :
            pow2k * Rrad * geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) / pow2k =
              Rrad * geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          field_simp [hp2_pos.ne']
        exact hpsi'.trans (hdiv.trans_eq hsimp)
      nlinarith
    have hcost_tot :
        ((geoSepStepM CS.gridK CS.MU coordM distM radM vs).countQueries (RealOp.honest inp) : ℝ) ≤
          geoSepStepConst d CS.gridK ply Bc Bd Br * (vs.length : ℝ) := by
      have hcost_decomp :
          (geoSepStepM CS.gridK CS.MU coordM distM radM vs).countQueries (RealOp.honest inp) =
            (findQuantileBoxM d coordM v0 vs).countQueries (RealOp.honest inp) +
            (findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).countQueries
              (RealOp.honest inp) +
            (dyadicShellCutM d distM radM piv Rrad vs).countQueries (RealOp.honest inp) +
            (partitionBallsM distM radM piv ρ vs).countQueries (RealOp.honest inp) := by
        rw [hbody, FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_bind]
        dsimp only [qbox, pivRes, piv, Rrad, ρ]
        omega
      have hcut_cost_eq :
          (dyadicShellCutM d distM radM piv Rrad vs).countQueries (RealOp.honest inp) =
            (buildIntervalsM distM radM piv vs).countQueries (RealOp.honest inp) + 3 +
            (activeFilterM (Q := Q) Rrad (2 * Rrad) ivs).countQueries (RealOp.honest inp) +
            (dyadicHalveAuxM (Q := Q) pow2k Rrad k Rrad (2 * Rrad)
              (ivs.filter (isActIv Rrad (2 * Rrad)))).countQueries (RealOp.honest inp) := by
        unfold dyadicShellCutM
        simp only [FreeM.countQueries_bind, cost_rOfNat, cost_rMul, eval_rOfNat, eval_rMul,
          Nat.cast_pow, Nat.cast_ofNat, eval_buildIntervalsM inp hd_ev hr_ev, eval_activeFilterM,
          ivs, k, pow2k]
        omega
      have hc1 := cost_findQuantileBoxM inp hcB v0 hd hne
      have hc2 := cost_findDensePivotM inp CS.gridK CS.MU hcB v0 qbox.1 qbox.2.2 vs
      have hc3a := cost_buildIntervalsM inp hdB hrB piv vs
      have hc3b := cost_activeFilterM (Q := Q) inp Rrad (2 * Rrad) ivs
      have hivs_len : ivs.length = vs.length := by simp [ivs]
      rw [hivs_len] at hc3b
      have hc3c := hdyad.2.2.2
      have hc4 := cost_partitionBallsM inp hdB hrB piv ρ vs
      have hA0_le : ((ivs.filter (isActIv Rrad (2 * Rrad))).length : ℝ) ≤ (vs.length : ℝ) := by
        have : (ivs.filter (isActIv Rrad (2 * Rrad))).length ≤ ivs.length :=
          List.length_filter_le ..
        rw [hivs_len] at this; exact_mod_cast this
      have hk_le_p : (k : ℝ) ≤ (vs.length : ℝ) := by exact_mod_cast (dyadicSteps_spec hd).1
      have hpsi0_div : intervalPsi pow2k Rrad Rrad (2 * Rrad) ivs / Rrad ≤
          2 * geoSepAlpha d ply * (vs.length : ℝ) := by
        have h1 : intervalPsi pow2k Rrad Rrad (2 * Rrad) ivs / Rrad ≤
            pow2k * geoSepAlpha d ply * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          rw [div_le_iff₀ hR_pos]
          linarith
        have h2 : pow2k ≤ 2 * (vs.length : ℝ) ^ (1 / (d : ℝ)) :=
          (two_pow_dyadicSteps_bounds hd hne).2
        have hp_pos : (0 : ℝ) < (vs.length : ℝ) := Nat.cast_pos.mpr (by omega)
        have h3 : pow2k * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 2 * (vs.length : ℝ) := by
          have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp_pos.le (1 - 1 / (d : ℝ)))
          have heq : 2 * (vs.length : ℝ) ^ (1 / (d : ℝ)) * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) =
              2 * (vs.length : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one]
          linarith
        have hα_pos := geoSepAlpha_pos d ply
        have h4 := mul_le_mul_of_nonneg_left h3 hα_pos.le
        linarith
      have hp1 : (1 : ℝ) ≤ (vs.length : ℝ) := by exact_mod_cast hne
      have hc1R : ((findQuantileBoxM d coordM v0 vs).countQueries (RealOp.honest inp) : ℝ) ≤
          ((d : ℝ) * ((Bc : ℝ) + 2006) + 1) * (vs.length : ℝ) := by
        have h1 : ((findQuantileBoxM d coordM v0 vs).countQueries (RealOp.honest inp) : ℝ) ≤
            (d : ℝ) * ((vs.length : ℝ) * ((Bc : ℝ) + 2001) + 5) + 1 := by exact_mod_cast hc1
        have h2 : (d : ℝ) * 5 ≤ (d : ℝ) * 5 * (vs.length : ℝ) :=
          le_mul_of_one_le_right (by positivity) hp1
        linarith only [h1, h2, hp1]
      have hc2R : ((findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).countQueries
          (RealOp.honest inp) : ℝ) ≤
          ((CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) + 4) *
            (vs.length : ℝ) := by
        have h1 : ((findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).countQueries
            (RealOp.honest inp) : ℝ) ≤
            (CS.gridK : ℝ) ^ d * ((d : ℝ) * 8 + (vs.length : ℝ) * ((d : ℝ) * ((Bc : ℝ) + 3) + 1)
              + 2) + 4 := by exact_mod_cast hc2
        have h2 : (CS.gridK : ℝ) ^ d * ((d : ℝ) * 8 + 2) ≤
            (CS.gridK : ℝ) ^ d * ((d : ℝ) * 8 + 2) * (vs.length : ℝ) :=
          le_mul_of_one_le_right (by positivity) hp1
        linarith only [h1, h2, hp1]
      have hc3aR : ((buildIntervalsM distM radM piv vs).countQueries (RealOp.honest inp) : ℝ) ≤
          ((Bd : ℝ) + (Br : ℝ) + 3) * (vs.length : ℝ) := by
        have h1 : ((buildIntervalsM distM radM piv vs).countQueries (RealOp.honest inp) : ℝ) ≤
            (vs.length : ℝ) * ((Bd : ℝ) + (Br : ℝ) + 3) := by exact_mod_cast hc3a
        linarith only [h1]
      have hc3bR : ((activeFilterM (Q := Q) Rrad (2 * Rrad) ivs).countQueries
          (RealOp.honest inp) : ℝ) ≤ 5 * (vs.length : ℝ) := by exact_mod_cast hc3b
      have hc3cR : ((dyadicHalveAuxM (Q := Q) pow2k Rrad k Rrad (2 * Rrad)
          (ivs.filter (isActIv Rrad (2 * Rrad)))).countQueries (RealOp.honest inp) : ℝ) ≤
          (37 + 108 * geoSepAlpha d ply) * (vs.length : ℝ) := by
        linarith only [hc3c, hA0_le, hpsi0_div, hk_le_p, hp1]
      have hc4R : ((partitionBallsM distM radM piv ρ vs).countQueries (RealOp.honest inp) : ℝ) ≤
          ((Bd : ℝ) + (Br : ℝ) + 5) * (vs.length : ℝ) := by
        have h1 : ((partitionBallsM distM radM piv ρ vs).countQueries (RealOp.honest inp) : ℝ) ≤
            (vs.length : ℝ) * ((Bd : ℝ) + (Br : ℝ) + 5) := by exact_mod_cast hc4
        linarith only [h1]
      have hnat_sum :
          ((geoSepStepM CS.gridK CS.MU coordM distM radM vs).countQueries (RealOp.honest inp) : ℝ) =
            ((findQuantileBoxM d coordM v0 vs).countQueries (RealOp.honest inp) : ℝ) +
            ((findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).countQueries
              (RealOp.honest inp) : ℝ) +
            ((buildIntervalsM distM radM piv vs).countQueries (RealOp.honest inp) : ℝ) +
            3 +
            ((activeFilterM (Q := Q) Rrad (2 * Rrad) ivs).countQueries (RealOp.honest inp) : ℝ) +
            ((dyadicHalveAuxM (Q := Q) pow2k Rrad k Rrad (2 * Rrad)
              (ivs.filter (isActIv Rrad (2 * Rrad)))).countQueries (RealOp.honest inp) : ℝ) +
            ((partitionBallsM distM radM piv ρ vs).countQueries (RealOp.honest inp) : ℝ) := by
        rw [hcost_decomp, hcut_cost_eq]
        simp only [Nat.cast_add, Nat.cast_ofNat]
        ring
      rw [hnat_sum]
      unfold geoSepStepConst
      have htot_eq :
          (((d : ℝ) * ((Bc : ℝ) + 2006) + 1) +
           ((CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) + 4) +
           ((Bd : ℝ) + (Br : ℝ) + 3) + 3 + 5 + (37 + 108 * geoSepAlpha d ply) +
           ((Bd : ℝ) + (Br : ℝ) + 5)) * (vs.length : ℝ) =
          (((d : ℝ) * ((Bc : ℝ) + 2006) +
            (CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) +
            2 * ((Bd : ℝ) + (Br : ℝ)) + 58 + 108 * geoSepAlpha d ply)) * (vs.length : ℝ) := by
        ring
      have h3_le : (3 : ℝ) ≤ 3 * (vs.length : ℝ) := by linarith only [hp1]
      calc
        ((findQuantileBoxM d coordM v0 vs).countQueries (RealOp.honest inp) : ℝ) +
            ((findDensePivotM CS.gridK CS.MU coordM v0 qbox.1 qbox.2.2 vs).countQueries
              (RealOp.honest inp) : ℝ) +
            ((buildIntervalsM distM radM piv vs).countQueries (RealOp.honest inp) : ℝ) +
            3 +
            ((activeFilterM (Q := Q) Rrad (2 * Rrad) ivs).countQueries (RealOp.honest inp) : ℝ) +
            ((dyadicHalveAuxM (Q := Q) pow2k Rrad k Rrad (2 * Rrad)
              (ivs.filter (isActIv Rrad (2 * Rrad)))).countQueries (RealOp.honest inp) : ℝ) +
            ((partitionBallsM distM radM piv ρ vs).countQueries (RealOp.honest inp) : ℝ)
          ≤ ((d : ℝ) * ((Bc : ℝ) + 2006) + 1) * (vs.length : ℝ) +
            ((CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) + 4) *
              (vs.length : ℝ) +
            ((Bd : ℝ) + (Br : ℝ) + 3) * (vs.length : ℝ) +
            3 * (vs.length : ℝ) +
            5 * (vs.length : ℝ) +
            (37 + 108 * geoSepAlpha d ply) * (vs.length : ℝ) +
            ((Bd : ℝ) + (Br : ℝ) + 5) * (vs.length : ℝ) := by
            linarith only [hc1R, hc2R, hc3aR, hc3bR, hc3cR, hc4R, h3_le]
        _ = (((d : ℝ) * ((Bc : ℝ) + 2006) + 1) +
             ((CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) + 4) +
             ((Bd : ℝ) + (Br : ℝ) + 3) + 3 + 5 + (37 + 108 * geoSepAlpha d ply) +
             ((Bd : ℝ) + (Br : ℝ) + 5)) * (vs.length : ℝ) := by ring
        _ = ((d : ℝ) * ((Bc : ℝ) + 2006) +
              (CS.gridK : ℝ) ^ d * (8 * (d : ℝ) + (d : ℝ) * ((Bc : ℝ) + 3) + 3) +
              2 * ((Bd : ℝ) + (Br : ℝ)) + 58 + 108 * geoSepAlpha d ply) *
            (vs.length : ℝ) := htot_eq
    exact ⟨hL_nd, hR_nd, hS_nd, hLR, hLS, hRS, hunion, hno_edge, hL_bal, hR_bal, hS_bd, hcost_tot⟩

end GeoSepCoreProofs

end Papers.arxiv_1607_02184
