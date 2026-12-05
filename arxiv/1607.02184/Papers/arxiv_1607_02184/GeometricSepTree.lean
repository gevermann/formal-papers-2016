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
public import Papers.arxiv_1607_02184.GeometricSepCore
public import Papers.arxiv_1607_02184.SepHierarchy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Separator Hierarchy and Overlap-Graph Builder

Implements the recursive `O(n log n)` separator-hierarchy and overlap-graph construction algorithms
on top of `geoSepStepM`, together with Euclidean distance evaluation in `RealM` and `O(n log n)`
total-vertex-sum bounds for separator trees (`main.tex:486-513`).

## Main definitions

* `SepTree.vertsSum`, `SepTree.depth`: total vertex count across all tree nodes and leaf depth.
* `geoSepExp`, `geoSepParams`: validated `SepParams` for `d`-dimensional bounded-ply ball systems.
* `euclidDistM`: `O(d)` Euclidean distance computation in `RealM` from coordinate queries.
* `geoSepRootM`, `buildGeoSepTreeM`, `collectLeafEdgesM`, `dedupAdjM`, `buildOverlapGraphM`:
  single-separator, separator-hierarchy, and duplicate-free overlap-graph builders in `RealM`.

## Main results

* `sepTree_vertsSum_le_nlogn`: `O(n log n)` bound on `T.vertsSum` for any valid separator tree.
* `geoSepRootM_spec_and_cost`: `O(n)` single-separator correctness and cost for all `n`.
* `buildOverlapGraphM_spec_and_cost`: `O(n log n)` separator-hierarchy and duplicate-free
  overlap-graph correctness and query complexity in any `CoordSpace d E`.
-/

public section

namespace Papers.arxiv_1607_02184

open Cslib Cslib.Algorithms.Lean.MaxFlow

/-! ### Separator Tree Total Vertex Sum (`O(n log n)`) -/

section SepTreeVertsSum

/-- Sum of vertex list lengths over all nodes (leaves and internal nodes) of a separator tree. -/
def SepTree.vertsSum {V : Type} : SepTree V → ℕ
  | .leaf vs => vs.length
  | .node vs _ _ _ tl tr => vs.length + tl.vertsSum + tr.vertsSum

/-- Leaf depth (height) of a separator tree. -/
def SepTree.depth {V : Type} : SepTree V → ℕ
  | .leaf _ => 0
  | .node _ _ _ _ tl tr => 1 + max tl.depth tr.depth

@[simp] theorem SepTree.vertsSum_leaf {V : Type} (vs : List V) :
    (SepTree.leaf vs).vertsSum = vs.length := by
  rfl

@[simp] theorem SepTree.vertsSum_node {V : Type} (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).vertsSum = vs.length + tl.vertsSum + tr.vertsSum := by
  rfl

@[simp] theorem SepTree.depth_leaf {V : Type} (vs : List V) :
    (SepTree.leaf vs).depth = 0 := by
  rfl

@[simp] theorem SepTree.depth_node {V : Type} (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).depth = 1 + max tl.depth tr.depth := by
  rfl

theorem sepTree_size_le_leafVertSum {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    T.size ≤ T.leafVertSum := by
  induction h with
  | leaf _ _ _ => simp
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion _ _ _ _ _ htl htr
      ihl ihr =>
    have hcard_u : vs.length = U.card := by
      rw [← List.toFinset_card_of_nodup hnd, hset]
    have hcard_l : tl.size = (l.toFinset ∪ s.toFinset).card := htl.size_eq_card
    have hcard_r : tr.size = (r.toFinset ∪ s.toFinset).card := htr.size_eq_card
    have hsub : U ⊆ (l.toFinset ∪ s.toFinset) ∪ (r.toFinset ∪ s.toFinset) := by
      intro x hx
      rw [← hunion] at hx
      simp only [Finset.mem_union] at hx ⊢
      tauto
    have hle : U.card ≤ (l.toFinset ∪ s.toFinset).card + (r.toFinset ∪ s.toFinset).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [SepTree.size_node, SepTree.leafVertSum_node]
    omega

theorem sepTree_vertsSum_le_depth_mul_leafVertSum {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {P : SepParams} {U : Finset V} {T : SepTree V}
    (h : IsSepHierarchyOn G P U T) :
    T.vertsSum ≤ (T.depth + 1) * T.leafVertSum := by
  induction h with
  | leaf _ _ _ => simp
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    have hsz : vs.length ≤ tl.leafVertSum + tr.leafVertSum := by
      simpa using sepTree_size_le_leafVertSum hfull
    have hml : tl.depth + 1 ≤ max tl.depth tr.depth + 1 := Nat.add_le_add_right (le_max_left _ _) 1
    have hmr : tr.depth + 1 ≤ max tl.depth tr.depth + 1 := Nat.add_le_add_right (le_max_right _ _) 1
    have h1 : tl.vertsSum ≤ (max tl.depth tr.depth + 1) * tl.leafVertSum :=
      ihl.trans (Nat.mul_le_mul_right _ hml)
    have h2 : tr.vertsSum ≤ (max tl.depth tr.depth + 1) * tr.leafVertSum :=
      ihr.trans (Nat.mul_le_mul_right _ hmr)
    simp only [SepTree.vertsSum_node, SepTree.depth_node, SepTree.leafVertSum_node]
    calc
      vs.length + tl.vertsSum + tr.vertsSum
          ≤ (tl.leafVertSum + tr.leafVertSum) +
            (max tl.depth tr.depth + 1) * tl.leafVertSum +
            (max tl.depth tr.depth + 1) * tr.leafVertSum := by omega
      _ = (1 + max tl.depth tr.depth + 1) * (tl.leafVertSum + tr.leafVertSum) := by ring

private theorem sepTree_depth_pow_bound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T)
    (hh : 1 ≤ T.depth) :
    1 ≤ P.s' ^ (T.depth - 1) * (T.size : ℝ) := by
  induction h with
  | leaf _ _ _ => simp at hh
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    simp only [SepTree.depth_node, SepTree.size_node, Nat.add_sub_cancel_left]
    by_cases hm0 : max tl.depth tr.depth = 0
    · rw [hm0, pow_zero, one_mul]
      have hp0 := P.hp₀
      exact_mod_cast (by omega : 1 ≤ vs.length)
    · have hchild : (tl.size : ℝ) ≤ P.s' * (vs.length : ℝ) ∧
          (tr.size : ℝ) ≤ P.s' * (vs.length : ℝ) := by
        have hv_ge : (P.p₀ : ℝ) ≤ (vs.length : ℝ) := by exact_mod_cast hbig.le
        have hshrink := P.s_add_sep_le_s' hv_ge
        have htl_sz : (tl.size : ℝ) ≤ (l.length : ℝ) + (s.length : ℝ) := by
          have h1 : tl.size ≤ l.length + s.length := by
            rw [htl.size_eq_card]
            calc
              (l.toFinset ∪ s.toFinset).card ≤ l.toFinset.card + s.toFinset.card :=
                Finset.card_union_le _ _
              _ = l.length + s.length := by
                rw [List.toFinset_card_of_nodup hl_nd, List.toFinset_card_of_nodup hs_nd]
          exact_mod_cast h1
        have htr_sz : (tr.size : ℝ) ≤ (r.length : ℝ) + (s.length : ℝ) := by
          have h1 : tr.size ≤ r.length + s.length := by
            rw [htr.size_eq_card]
            calc
              (r.toFinset ∪ s.toFinset).card ≤ r.toFinset.card + s.toFinset.card :=
                Finset.card_union_le _ _
              _ = r.length + s.length := by
                rw [List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hs_nd]
          exact_mod_cast h1
        exact ⟨by linarith, by linarith⟩
      rcases le_total tl.depth tr.depth with hlr_h | hrl_h
      · have hmax : max tl.depth tr.depth = tr.depth := max_eq_right hlr_h
        have htr1 : 1 ≤ tr.depth := by omega
        have hih := ihr htr1
        rw [hmax]
        have hpow : P.s' ^ tr.depth = P.s' ^ (tr.depth - 1) * P.s' := by
          have : tr.depth = tr.depth - 1 + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ]
        rw [hpow, mul_assoc]
        exact hih.trans (mul_le_mul_of_nonneg_left hchild.2 (pow_nonneg P.s'_pos.le _))
      · have hmax : max tl.depth tr.depth = tl.depth := max_eq_left hrl_h
        have htl1 : 1 ≤ tl.depth := by omega
        have hih := ihl htl1
        rw [hmax]
        have hpow : P.s' ^ tl.depth = P.s' ^ (tl.depth - 1) * P.s' := by
          have : tl.depth = tl.depth - 1 + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ]
        rw [hpow, mul_assoc]
        exact hih.trans (mul_le_mul_of_nonneg_left hchild.1 (pow_nonneg P.s'_pos.le _))

/-- Logarithmic depth bound for any valid separator hierarchy `T`. -/
theorem sepTree_depth_le_log {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T)
    (hne : 1 ≤ T.size) :
    (T.depth : ℝ) ≤ Real.log (T.size : ℝ) / (-Real.log P.s') + 1 := by
  have hs'_pos : 0 < P.s' := P.s'_pos
  have hs'_lt1 : P.s' < 1 := P.s'_lt_one
  have hneg_log_pos : 0 < -Real.log P.s' := neg_pos.mpr (Real.log_neg hs'_pos hs'_lt1)
  have hsz_ge1 : (1 : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast hne
  have hsz_pos : (0 : ℝ) < (T.size : ℝ) := lt_of_lt_of_le zero_lt_one hsz_ge1
  by_cases hh0 : T.depth = 0
  · rw [hh0, Nat.cast_zero]
    have hlog_nn : 0 ≤ Real.log (T.size : ℝ) := Real.log_nonneg hsz_ge1
    have hdiv_nn : 0 ≤ Real.log (T.size : ℝ) / (-Real.log P.s') :=
      div_nonneg hlog_nn hneg_log_pos.le
    linarith
  · have hh1 : 1 ≤ T.depth := Nat.pos_of_ne_zero hh0
    have hbd := sepTree_depth_pow_bound h hh1
    have hlog := Real.log_le_log zero_lt_one hbd
    rw [Real.log_one, Real.log_mul (pow_pos hs'_pos _).ne' hsz_pos.ne', Real.log_pow] at hlog
    have hhm1 : ((T.depth - 1 : ℕ) : ℝ) = (T.depth : ℝ) - 1 := by
      rw [Nat.cast_sub hh1, Nat.cast_one]
    rw [hhm1] at hlog
    have hmul : ((T.depth : ℝ) - 1) * (-Real.log P.s') ≤ Real.log (T.size : ℝ) := by linarith
    have hdiv : (T.depth : ℝ) - 1 ≤ Real.log (T.size : ℝ) / (-Real.log P.s') :=
      (le_div_iff₀ hneg_log_pos).mpr hmul
    linarith

/-- Universal `O(n log n)` bound on the sum of vertex counts across all nodes of `T`. -/
theorem sepTree_vertsSum_le_nlogn {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {P : SepParams} {U : Finset V} {T : SepTree V} (h : IsSepHierarchyOn G P U T)
    (hne : 1 ≤ T.size) :
    (T.vertsSum : ℝ) ≤
      P.linConst 1 0 0 * ((Real.log (T.size : ℝ) / (-Real.log P.s') + 2) * (T.size : ℝ)) := by
  have h1 : (T.vertsSum : ℝ) ≤ ((T.depth : ℝ) + 1) * (T.leafVertSum : ℝ) := by
    exact_mod_cast sepTree_vertsSum_le_depth_mul_leafVertSum h
  have h2 := sepTree_depth_le_log h hne
  have h3 := sepTree_leafVertSum_le h
  have hlv_nn : (0 : ℝ) ≤ (T.leafVertSum : ℝ) := Nat.cast_nonneg _
  have hlog_nn : 0 ≤ Real.log (T.size : ℝ) := Real.log_nonneg (by exact_mod_cast hne)
  have hneg_log_pos : 0 < -Real.log P.s' := neg_pos.mpr (Real.log_neg P.s'_pos P.s'_lt_one)
  have hfac_nn : 0 ≤ Real.log (T.size : ℝ) / (-Real.log P.s') + 2 := by positivity
  calc
    (T.vertsSum : ℝ) ≤ ((T.depth : ℝ) + 1) * (T.leafVertSum : ℝ) := h1
    _ ≤ (Real.log (T.size : ℝ) / (-Real.log P.s') + 2) * (T.leafVertSum : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hlv_nn
    _ ≤ (Real.log (T.size : ℝ) / (-Real.log P.s') + 2) * (P.linConst 1 0 0 * (T.size : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 hfac_nn
    _ = P.linConst 1 0 0 * ((Real.log (T.size : ℝ) / (-Real.log P.s') + 2) * (T.size : ℝ)) := by
      ring

end SepTreeVertsSum

/-! ### Geometric Separator Parameters and Euclidean Distance in `RealM` -/

section GeoSepParamsAndEuclid

/-- Separator exponent for `d`-dimensional ball systems: `1 - 1/d` for `d ≥ 2` and `1/2` for
`d = 1` (so `0 < geoSepExp d < 1` holds for all `d ≥ 1`, while `1 - 1/d ≤ geoSepExp d`). -/
noncomputable def geoSepExp (d : ℕ) : ℝ :=
  if 2 ≤ d then 1 - 1 / (d : ℝ) else 1 / 2

theorem geoSepExp_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    geoSepExp d = 1 - 1 / (d : ℝ) := by
  simp [geoSepExp, hd]

theorem geoSepExp_pos (d : ℕ) : 0 < geoSepExp d := by
  unfold geoSepExp
  split_ifs with h
  · have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
    have h1 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
    linarith
  · norm_num

theorem geoSepExp_lt_one (d : ℕ) : geoSepExp d < 1 := by
  unfold geoSepExp
  split_ifs with h
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have h1 : 0 < 1 / (d : ℝ) := div_pos zero_lt_one hd_pos
    linarith
  · norm_num

theorem rpow_one_sub_inv_le_geoSepExp {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (1 - 1 / (d : ℝ)) ≤ x ^ geoSepExp d := by
  apply Real.rpow_le_rpow_of_exponent_le hx
  unfold geoSepExp
  split_ifs with h2
  · exact le_rfl
  · have hd1 : d = 1 := by omega
    subst hd1
    norm_num

/-- Validated `SepParams` for `d`-dimensional bounded-ply ball systems with coordinate frame
parameter `K ≥ 5` and ply bound `ply`. Ensures `p₀ ≥ 2 * max 1 ply`. -/
noncomputable def geoSepParams (d K ply : ℕ) (hK : 5 ≤ K) : SepParams :=
  let α := geoSepAlpha d (max 1 ply)
  let s := geoSepBalance d K
  let c := geoSepExp d
  let p₀ := max (2 * max 1 ply) (Nat.ceil ((2 * α / (1 - s)) ^ ((1 - c)⁻¹)))
  { α := α
    s := s
    c := c
    p₀ := p₀
    hα := geoSepAlpha_pos d (max 1 ply)
    hs0 := geoSepBalance_pos hK
    hs1 := geoSepBalance_lt_one hK
    hc0 := geoSepExp_pos d
    hc1 := geoSepExp_lt_one d
    hp₀ := le_trans (by omega : 1 ≤ 2 * max 1 ply) (le_max_left _ _)
    hshrink := by
      have hα := geoSepAlpha_pos d (max 1 ply)
      have hs1 := geoSepBalance_lt_one (d := d) hK
      have hc1 := geoSepExp_lt_one d
      have h1ms : 0 < 1 - s := by linarith
      have h1mc : 0 < 1 - c := by linarith
      have hbase_pos : 0 < 2 * α / (1 - s) := div_pos (by linarith) h1ms
      have hp0_ge : (2 * α / (1 - s)) ^ ((1 - c)⁻¹) ≤ (p₀ : ℝ) := by
        calc
          (2 * α / (1 - s)) ^ ((1 - c)⁻¹)
              ≤ (Nat.ceil ((2 * α / (1 - s)) ^ ((1 - c)⁻¹)) : ℝ) := Nat.le_ceil _
          _ ≤ (p₀ : ℝ) := by exact_mod_cast le_max_right (2 * max 1 ply) _
      have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by
        have h1 : 1 ≤ p₀ := le_trans (by omega : 1 ≤ 2 * max 1 ply) (le_max_left _ _)
        exact_mod_cast h1
      have hpow : 2 * α / (1 - s) ≤ (p₀ : ℝ) ^ (1 - c) := by
        have h1 : ((2 * α / (1 - s)) ^ ((1 - c)⁻¹)) ^ (1 - c) ≤ (p₀ : ℝ) ^ (1 - c) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hp0_ge h1mc.le
        rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1mc.ne', Real.rpow_one] at h1
        exact h1
      have hmul : 2 * α ≤ (1 - s) * (p₀ : ℝ) ^ (1 - c) := by
        have := (div_le_iff₀ h1ms).mp hpow
        linarith
      have hpc_pos : 0 < (p₀ : ℝ) ^ c := Real.rpow_pos_of_pos hp0_pos _
      have hmul2 : 2 * α * (p₀ : ℝ) ^ c ≤ (1 - s) * ((p₀ : ℝ) ^ (1 - c) * (p₀ : ℝ) ^ c) := by
        have := mul_le_mul_of_nonneg_right hmul hpc_pos.le
        linarith
      rw [← Real.rpow_add hp0_pos, sub_add_cancel, Real.rpow_one] at hmul2
      linarith }

theorem geoSepParams_α (d K ply : ℕ) (hK : 5 ≤ K) :
    (geoSepParams d K ply hK).α = geoSepAlpha d (max 1 ply) := by
  rfl

theorem geoSepParams_s (d K ply : ℕ) (hK : 5 ≤ K) :
    (geoSepParams d K ply hK).s = geoSepBalance d K := by
  rfl

theorem geoSepParams_c (d K ply : ℕ) (hK : 5 ≤ K) :
    (geoSepParams d K ply hK).c = geoSepExp d := by
  rfl

theorem two_mul_max_le_geoSepParams_p₀ (d K ply : ℕ) (hK : 5 ≤ K) :
    2 * max 1 ply ≤ (geoSepParams d K ply hK).p₀ :=
  le_max_left _ _

/-- Compute Euclidean distance between two points `u, v` from coordinate queries in `O(d)` steps. -/
def euclidDistM {R Q : Type} {n d : ℕ} (coordM : Fin n → Fin d → RealM R Q R)
    (u v : Fin n) : RealM R Q R := do
  let z ← rOfNat 0
  let sq ← forFinM d z fun a acc ↦ do
    let xu ← coordM u a
    let xv ← coordM v a
    let diff ← rSub xu xv
    let prod ← rMul diff diff
    rAdd acc prod
  rSqrt sq

theorem eval_euclidDistM {Q : Type} (inp : Q → ℝ) {n d : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin d)}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = (p v).ofLp a)
    (u v : Fin n) :
    (euclidDistM coordM u v).eval (RealOp.honest inp) = dist (p u) (p v) := by
  let step : Fin d → ℝ → RealM ℝ Q ℝ := fun a acc ↦ do
    let xu ← coordM u a
    let xv ← coordM v a
    let diff ← rSub xu xv
    let prod ← rMul diff diff
    rAdd acc prod
  have hloop : ∀ (k : ℕ) (hk : k ≤ d),
      (forFinAux d step k hk (0 : ℝ)).eval (RealOp.honest inp) =
        ∑ a : Fin d, if a.val < k then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0 := by
    intro k hk
    induction k with
    | zero => simp [eval_forFinAux_zero]
    | succ k ih =>
      rw [eval_forFinAux_succ, ih (Nat.le_of_succ_le hk)]
      have hstep : (step ⟨k, hk⟩
          (∑ a : Fin d, if a.val < k then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0)).eval
          (RealOp.honest inp) =
          (∑ a : Fin d, if a.val < k then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0) +
          ((p u).ofLp ⟨k, hk⟩ - (p v).ofLp ⟨k, hk⟩) ^ 2 := by
        simp only [step, FreeM.eval_bind, hc, eval_rSub, eval_rMul, eval_rAdd]
        ring
      rw [hstep]
      have hsplit : ∀ a : Fin d,
          (if a.val < k + 1 then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0) =
          (if a.val < k then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0) +
          (if a = ⟨k, hk⟩ then ((p u).ofLp a - (p v).ofLp a) ^ 2 else 0) := by
        intro a
        by_cases h1 : a.val < k
        · have hne : a ≠ ⟨k, hk⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have h2 : a.val < k + 1 := by omega
          simp [h1, h2, hne]
        · by_cases heq : a = ⟨k, hk⟩
          · subst heq; simp
          · have h2 : ¬ a.val < k + 1 := fun hlt ↦ by
              apply heq; exact Fin.ext (by dsimp only; omega)
            simp [h1, h2, heq]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
  have hfm : (forFinM d (0 : ℝ) step).eval (RealOp.honest inp) =
      ∑ a : Fin d, ((p u).ofLp a - (p v).ofLp a) ^ 2 := by
    rw [eval_forFinM, hloop d le_rfl]
    refine Finset.sum_congr rfl fun a _ ↦ by simp [a.isLt]
  unfold euclidDistM
  simp only [FreeM.eval_bind, eval_rOfNat, Nat.cast_zero, eval_rSqrt]
  change Real.sqrt ((forFinM d (0 : ℝ) step).eval (RealOp.honest inp)) = dist (p u) (p v)
  rw [hfm, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

theorem cost_euclidDistM {Q : Type} (inp : Q → ℝ) {n d Bc : ℕ}
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    (u v : Fin n) :
    (euclidDistM coordM u v).countQueries (RealOp.honest inp) ≤ d * (2 * Bc + 4) + 2 := by
  unfold euclidDistM
  simp only [FreeM.countQueries_bind, eval_rOfNat, Nat.cast_zero, cost_rOfNat, cost_rSqrt]
  have h1 := cost_forFinM_le (Q := Q) inp (n := d) (B := 2 * Bc + 3) (init := (0 : ℝ))
    (f := fun a acc ↦ do
      let xu ← coordM u a
      let xv ← coordM v a
      let diff ← rSub xu xv
      let prod ← rMul diff diff
      rAdd acc prod)
    (fun a acc ↦ by
      simp only [FreeM.countQueries_bind, cost_rSub, cost_rMul, cost_rAdd]
      have hcu := hcB u a
      have hcv := hcB v a
      omega)
  have hmul : d * (2 * Bc + 3 + 1) = d * (2 * Bc + 4) := by ring
  omega

end GeoSepParamsAndEuclid

/-! ### Recursive Separator Hierarchy & Overlap-Graph Construction in `RealM` -/

section BuildHierarchyAndGraph

/-- Counted list concatenation in `RealM`, charging `xs.length` steps. -/
def appendCountedM {R Q α : Type} : List α → List α → RealM R Q (List α)
  | [], ys => pure ys
  | x :: xs, ys => do
    let _ ← rStep
    let rest ← appendCountedM xs ys
    pure (x :: rest)

private theorem eval_appendCountedM {Q α : Type} (inp : Q → ℝ) (xs ys : List α) :
    (appendCountedM (R := ℝ) (Q := Q) xs ys).eval (RealOp.honest inp) = xs ++ ys := by
  induction xs with
  | nil => simp [appendCountedM]
  | cons x xs ih => simp [appendCountedM, ih]

private theorem cost_appendCountedM {Q α : Type} (inp : Q → ℝ) (xs ys : List α) :
    (appendCountedM (R := ℝ) (Q := Q) xs ys).countQueries (RealOp.honest inp) = xs.length := by
  induction xs with
  | nil => simp [appendCountedM]
  | cons x xs ih =>
    simp only [appendCountedM, FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_pure,
      List.length_cons, ih]
    omega

/-- Fuel-guarded recursive separator-hierarchy builder in `RealM` (`main.tex:490, 512`). -/
def buildGeoSepTreeAuxM {R Q : Type} {n d : ℕ} (p₀ K MU : ℕ)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R)
    (radM : Fin n → RealM R Q R) :
    ℕ → List (Fin n) → RealM R Q (SepTree (Fin n))
  | 0, vs => do
    let _ ← rStep
    pure (.leaf vs)
  | fuel + 1, vs => do
    let _ ← rStep
    if vs.length ≤ p₀ then
      pure (.leaf vs)
    else do
      let res ← geoSepStepM K MU coordM distM radM vs
      let ls ← appendCountedM res.1 res.2.2
      let rs ← appendCountedM res.2.1 res.2.2
      let tl ← buildGeoSepTreeAuxM p₀ K MU coordM distM radM fuel ls
      let tr ← buildGeoSepTreeAuxM p₀ K MU coordM distM radM fuel rs
      pure (.node vs res.1 res.2.1 res.2.2 tl tr)

/-- Top-level deterministic `O(n log n)` separator-hierarchy builder on `Fin n`. -/
def buildGeoSepTreeM {R Q : Type} {n d : ℕ} (p₀ K MU : ℕ)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R)
    (radM : Fin n → RealM R Q R) :
    RealM R Q (SepTree (Fin n)) :=
  buildGeoSepTreeAuxM p₀ K MU coordM distM radM n (List.finRange n)

/-- Top-level deterministic `O(n)` single-separator routine on `Fin n`. -/
def geoSepRootM {R Q : Type} {n d : ℕ} (p₀ K MU : ℕ)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R)
    (radM : Fin n → RealM R Q R) :
    RealM R Q (List (Fin n)) := do
  let _ ← rStep
  if n ≤ p₀ then
    pure (List.finRange n)
  else do
    let res ← geoSepStepM K MU coordM distM radM (List.finRange n)
    pure res.2.2

/-- Collect all adjacent ordered pairs `(u, v)` (`u ∈ us`, `v ∈ vs`) into an adjacency vector. -/
def collectPairsInnerM {R Q : Type} {n : ℕ}
    (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R)
    (u : Fin n) : List (Fin n) → Vector (List (Fin n)) n → RealM R Q (Vector (List (Fin n)) n)
  | [], acc => pure acc
  | v :: rest, acc => do
    let _ ← rStep
    if u = v then
      collectPairsInnerM distM radM u rest acc
    else do
      let d ← distM u v
      let ru ← radM u
      let rv ← radM v
      let s ← rAdd ru rv
      let ok ← rLe d s
      let acc' := if ok then vset acc u (v :: vget acc u) else acc
      collectPairsInnerM distM radM u rest acc'

/-- Outer loop over all vertices in a leaf of a separator tree. -/
def collectLeafPairsM {R Q : Type} {n : ℕ}
    (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R)
    (allVs : List (Fin n)) :
    List (Fin n) → Vector (List (Fin n)) n → RealM R Q (Vector (List (Fin n)) n)
  | [], acc => pure acc
  | u :: rest, acc => do
    let acc' ← collectPairsInnerM distM radM u allVs acc
    collectLeafPairsM distM radM allVs rest acc'

/-- Traverse all leaves of `T` and push every discovered edge of the ball intersection graph into
the raw adjacency vector. -/
def collectLeafEdgesM {R Q : Type} {n : ℕ}
    (distM : Fin n → Fin n → RealM R Q R) (radM : Fin n → RealM R Q R) :
    SepTree (Fin n) → Vector (List (Fin n)) n → RealM R Q (Vector (List (Fin n)) n)
  | .leaf vs, acc => do
    let _ ← rStep
    collectLeafPairsM distM radM vs vs acc
  | .node _ _ _ _ tl tr, acc => do
    let _ ← rStep
    let acc1 ← collectLeafEdgesM distM radM tl acc
    collectLeafEdgesM distM radM tr acc1

/-- Timestamp-based `O(|L|)` deduplication of one adjacency list. -/
def dedupListM {R Q : Type} {n : ℕ} (stamp : ℕ) :
    List (Fin n) → Vector ℕ n → List (Fin n) → RealM R Q (Vector ℕ n × List (Fin n))
  | [], seen, acc => pure (seen, acc)
  | v :: rest, seen, acc => do
    let _ ← rStep
    if vget seen v = stamp then
      dedupListM stamp rest seen acc
    else
      dedupListM stamp rest (vset seen v stamp) (v :: acc)

/-- Deduplicate all `n` adjacency lists in total `O(n + ∑ |rawAdj[u]|)` time via timestamps. -/
def dedupAdjM {R Q : Type} {n : ℕ} (rawAdj : Vector (List (Fin n)) n) :
    RealM R Q (Vector (List (Fin n)) n) := do
  let res ← forFinM n (Vector.replicate n 0, Vector.replicate n []) fun u st ↦ do
    let p ← dedupListM (u.val + 1) (vget rawAdj u) st.1 []
    pure (p.1, vset st.2 u p.2)
  pure res.2

/-- Full `O(n log n)` separator-hierarchy and overlap-graph builder in `RealM`
(`main.tex:490, 512`). -/
def buildOverlapGraphM {R Q : Type} {n d : ℕ} (p₀ K MU : ℕ)
    (coordM : Fin n → Fin d → RealM R Q R)
    (distM : Fin n → Fin n → RealM R Q R)
    (radM : Fin n → RealM R Q R) :
    RealM R Q (SepTree (Fin n) × Vector (List (Fin n)) n) := do
  let T ← buildGeoSepTreeM p₀ K MU coordM distM radM
  let raw ← collectLeafEdgesM distM radM T (Vector.replicate n [])
  let adj ← dedupAdjM raw
  pure (T, adj)

end BuildHierarchyAndGraph

/-! ### Correctness and `O(n log n)` Cost Proofs -/

section BuildProofs

variable {Q : Type} (inp : Q → ℝ)

private theorem buildGeoSepTreeAuxM_spec_and_cost {n d ply Bc Bd Br : ℕ}
    (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply) (hpos : ∀ i, 0 < (b i).radius)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br) :
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    ∀ (fuel : ℕ) (vs : List (Fin n)), vs.length ≤ fuel → vs.Nodup →
      let T := (buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM fuel vs).eval
        (RealOp.honest inp)
      IsSepHierarchyOn (ballIntersectionGraph b) P vs.toFinset T ∧
      ((buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM fuel vs).countQueries
        (RealOp.honest inp) : ℝ) ≤
        (T.nodeCount : ℝ) +
          (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * (T.vertsSum : ℝ) := by
  intro P fuel
  induction fuel with
  | zero =>
    intro vs hlen hnd
    have h0 : vs.length = 0 := by omega
    have hsmall : vs.length ≤ P.p₀ := by omega
    refine ⟨?_, ?_⟩
    · simp only [buildGeoSepTreeAuxM, FreeM.eval_bind, FreeM.eval_pure]
      exact IsSepHierarchyOn.leaf hnd rfl hsmall
    · simp only [buildGeoSepTreeAuxM, FreeM.eval_bind, FreeM.eval_pure,
        FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_pure, add_zero,
        SepTree.nodeCount_leaf, SepTree.vertsSum_leaf, h0, Nat.cast_one, Nat.cast_zero, mul_zero]
      linarith
  | succ fuel ih =>
    intro vs hlen hnd
    by_cases hsmall : vs.length ≤ P.p₀
    · refine ⟨?_, ?_⟩
      · simp only [buildGeoSepTreeAuxM, FreeM.eval_bind, ite_eq_left hsmall, FreeM.eval_pure]
        exact IsSepHierarchyOn.leaf hnd rfl hsmall
      · simp only [buildGeoSepTreeAuxM, FreeM.eval_bind, ite_eq_left hsmall, FreeM.eval_pure,
          FreeM.countQueries_bind, cost_rStep, FreeM.countQueries_pure, add_zero,
          SepTree.nodeCount_leaf, SepTree.vertsSum_leaf, Nat.cast_one]
        have hC_nn : 0 ≤ geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2 := by
          have := geoSepStepConst_nonneg d CS.gridK (max 1 ply) Bc Bd Br
          linarith
        have hvs_nn : (0 : ℝ) ≤ (vs.length : ℝ) := Nat.cast_nonneg _
        nlinarith
    · have hbig : P.p₀ < vs.length := Nat.lt_of_not_ge hsmall
      have hply_max : ballPly b ≤ max 1 ply := hply.trans (le_max_right 1 ply)
      have h2ply : 2 * max 1 ply < vs.length :=
        lt_of_le_of_lt (two_mul_max_le_geoSepParams_p₀ d CS.gridK ply CS.five_le_gridK) hbig
      have hstep := geoSepStepM_spec_and_cost inp hd (le_max_left 1 ply) CS hply_max hpos
        hc hcB hd_ev hdB hr_ev hrB hnd h2ply
      set res := (geoSepStepM CS.gridK CS.MU coordM distM radM vs).eval (RealOp.honest inp)
      obtain ⟨hL_nd, hR_nd, hS_nd, hLR, hLS, hRS, hunion, hno_edge, hL_bal, hR_bal, hS_bd,
        hcost_step⟩ := hstep
      have hne1 : (1 : ℝ) ≤ (vs.length : ℝ) := by
        have := P.hp₀; exact_mod_cast (by omega : 1 ≤ vs.length)
      have hS_P : (res.2.2.length : ℝ) ≤ P.α * (vs.length : ℝ) ^ P.c := by
        have h1 := rpow_one_sub_inv_le_geoSepExp hd hne1
        have hα_pos : 0 < geoSepAlpha d (max 1 ply) := geoSepAlpha_pos d (max 1 ply)
        calc
          (res.2.2.length : ℝ) ≤ geoSepAlpha d (max 1 ply) * (vs.length : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            hS_bd
          _ ≤ geoSepAlpha d (max 1 ply) * (vs.length : ℝ) ^ geoSepExp d :=
            mul_le_mul_of_nonneg_left h1 hα_pos.le
          _ = P.α * (vs.length : ℝ) ^ P.c := rfl
      have hL_P : (res.1.length : ℝ) ≤ P.s * (vs.length : ℝ) := hL_bal
      have hR_P : (res.2.1.length : ℝ) ≤ P.s * (vs.length : ℝ) := hR_bal
      have hshrink := P.s_add_sep_le_s' (by exact_mod_cast hbig.le : (P.p₀ : ℝ) ≤ vs.length)
      have hLS_lt : (res.1 ++ res.2.2).length < vs.length := by
        have h1 : ((res.1 ++ res.2.2).length : ℝ) < (vs.length : ℝ) := by
          rw [List.length_append, Nat.cast_add]
          have hv_pos : (0 : ℝ) < (vs.length : ℝ) := lt_of_lt_of_le zero_lt_one hne1
          have hs'_lt : P.s' * (vs.length : ℝ) < (vs.length : ℝ) := by nlinarith [P.s'_lt_one]
          linarith
        exact_mod_cast h1
      have hRS_lt : (res.2.1 ++ res.2.2).length < vs.length := by
        have h1 : ((res.2.1 ++ res.2.2).length : ℝ) < (vs.length : ℝ) := by
          rw [List.length_append, Nat.cast_add]
          have hv_pos : (0 : ℝ) < (vs.length : ℝ) := lt_of_lt_of_le zero_lt_one hne1
          have hs'_lt : P.s' * (vs.length : ℝ) < (vs.length : ℝ) := by nlinarith [P.s'_lt_one]
          linarith
        exact_mod_cast h1
      have hLS_nd : (res.1 ++ res.2.2).Nodup := by
        rw [List.nodup_append]
        refine ⟨hL_nd, hS_nd, fun a ha b hb hab ↦ ?_⟩
        subst hab
        exact Finset.disjoint_left.mp hLS (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      have hRS_nd : (res.2.1 ++ res.2.2).Nodup := by
        rw [List.nodup_append]
        refine ⟨hR_nd, hS_nd, fun a ha b hb hab ↦ ?_⟩
        subst hab
        exact Finset.disjoint_left.mp hRS (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      obtain ⟨htl, hctl⟩ := ih (res.1 ++ res.2.2) (by omega) hLS_nd
      obtain ⟨htr, hctr⟩ := ih (res.2.1 ++ res.2.2) (by omega) hRS_nd
      have hLS_set : (res.1 ++ res.2.2).toFinset = res.1.toFinset ∪ res.2.2.toFinset :=
        List.toFinset_append
      have hRS_set : (res.2.1 ++ res.2.2).toFinset = res.2.1.toFinset ∪ res.2.2.toFinset :=
        List.toFinset_append
      rw [hLS_set] at htl
      rw [hRS_set] at htr
      have heval_eq :
          (buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM (fuel + 1) vs).eval
            (RealOp.honest inp) =
          .node vs res.1 res.2.1 res.2.2
            ((buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM fuel
              (res.1 ++ res.2.2)).eval (RealOp.honest inp))
            ((buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM fuel
              (res.2.1 ++ res.2.2)).eval (RealOp.honest inp)) := by
        simp only [buildGeoSepTreeAuxM, FreeM.eval_bind, ite_eq_right hsmall,
          eval_appendCountedM, FreeM.eval_pure]
        rfl
      refine ⟨?_, ?_⟩
      · rw [heval_eq]
        exact IsSepHierarchyOn.node hnd rfl hL_nd hR_nd hS_nd hLR hLS hRS hunion hno_edge hbig
          hL_P hR_P hS_P htl htr
      · rw [heval_eq]
        simp only [buildGeoSepTreeAuxM, FreeM.countQueries_bind, cost_rStep, ite_eq_right hsmall,
          eval_appendCountedM, cost_appendCountedM, FreeM.countQueries_pure, add_zero,
          SepTree.nodeCount_node, SepTree.vertsSum_node]
        have hL_le_v : (res.1.length : ℝ) ≤ (vs.length : ℝ) := by
          have : res.1.length ≤ (res.1 ++ res.2.2).length := by simp
          exact_mod_cast (by omega : res.1.length ≤ vs.length)
        have hR_le_v : (res.2.1.length : ℝ) ≤ (vs.length : ℝ) := by
          have : res.2.1.length ≤ (res.2.1 ++ res.2.2).length := by simp
          exact_mod_cast (by omega : res.2.1.length ≤ vs.length)
        simp only [Nat.cast_add, Nat.cast_one]
        linarith only [hcost_step, hctl, hctr, hL_le_v, hR_le_v]

private theorem collectPairsInnerM_spec_and_cost {n Bd Br : ℕ} {E : Type*} [PseudoMetricSpace E]
    {b : Fin n → MetricBall E}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br)
    (u : Fin n) (vs : List (Fin n)) (acc : Vector (List (Fin n)) n) :
    let out := (collectPairsInnerM distM radM u vs acc).eval (RealOp.honest inp)
    (∀ x y, y ∈ vget out x ↔
      y ∈ vget acc x ∨ (x = u ∧ y ∈ vs ∧ (ballIntersectionGraph b).Adj u y)) ∧
    (∑ x : Fin n, (vget out x).length) ≤ (∑ x : Fin n, (vget acc x).length) + vs.length ∧
    (collectPairsInnerM distM radM u vs acc).countQueries (RealOp.honest inp) ≤
      vs.length * (Bd + 2 * Br + 3) := by
  classical
  induction vs generalizing acc with
  | nil => simp [collectPairsInnerM]
  | cons v rest ih =>
    by_cases huv : u = v
    · have hev : (collectPairsInnerM distM radM u (v :: rest) acc).eval (RealOp.honest inp) =
          (collectPairsInnerM distM radM u rest acc).eval (RealOp.honest inp) := by
        simp [collectPairsInnerM, huv]
      have hcost : (collectPairsInnerM distM radM u (v :: rest) acc).countQueries
            (RealOp.honest inp) =
          1 + (collectPairsInnerM distM radM u rest acc).countQueries (RealOp.honest inp) := by
        simp [collectPairsInnerM, huv]
      obtain ⟨hmem, hlen, hcb⟩ := ih acc
      refine ⟨fun x y ↦ ?_, ?_, ?_⟩
      · rw [hev, hmem]
        constructor
        · rintro (h | ⟨rfl, hy, hadj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hy, hadj⟩
        · rintro (h | ⟨rfl, hy, hadj⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact absurd huv (ballIntersectionGraph_adj.mp hadj).1
            · exact Or.inr ⟨rfl, hy', hadj⟩
      · rw [hev]; simp only [List.length_cons]; omega
      · rw [hcost]; simp only [List.length_cons]; nlinarith
    · set ok : Bool := decide (dist (b u).center (b v).center ≤ (b u).radius + (b v).radius)
      set acc' : Vector (List (Fin n)) n := if ok then vset acc u (v :: vget acc u) else acc
      have hev : (collectPairsInnerM distM radM u (v :: rest) acc).eval (RealOp.honest inp) =
          (collectPairsInnerM distM radM u rest acc').eval (RealOp.honest inp) := by
        simp [collectPairsInnerM, huv, hd_ev, hr_ev, ok, acc']
      have hcost : (collectPairsInnerM distM radM u (v :: rest) acc).countQueries
            (RealOp.honest inp) ≤
          (Bd + 2 * Br + 3) +
            (collectPairsInnerM distM radM u rest acc').countQueries (RealOp.honest inp) := by
        simp only [collectPairsInnerM, FreeM.countQueries_bind, cost_rStep,
          ite_eq_right huv, hd_ev, hr_ev, eval_rAdd, eval_rLe, cost_rAdd, cost_rLe]
        have h1 := hdB u v
        have h2 := hrB u
        have h3 := hrB v
        change 1 + ((distM u v).countQueries (RealOp.honest inp) +
          ((radM u).countQueries (RealOp.honest inp) +
          ((radM v).countQueries (RealOp.honest inp) +
          (1 + (1 + (collectPairsInnerM distM radM u rest acc').countQueries
            (RealOp.honest inp)))))) ≤ _
        omega
      obtain ⟨hmem, hlen, hcb⟩ := ih acc'
      have hacc'_mem : ∀ x y, y ∈ vget acc' x ↔
          y ∈ vget acc x ∨ (x = u ∧ y = v ∧ (ballIntersectionGraph b).Adj u v) := by
        intro x y
        by_cases hok : ok = true
        · have hadj : (ballIntersectionGraph b).Adj u v := by
            rw [ballIntersectionGraph_adj]
            exact ⟨huv, decide_eq_true_eq.mp hok⟩
          have ha' : acc' = vset acc u (v :: vget acc u) := by simp [acc', hok]
          rw [ha']
          by_cases hxu : x = u
          · subst hxu
            rw [vget_vset_self, List.mem_cons]
            constructor
            · rintro (rfl | h)
              · exact Or.inr ⟨rfl, rfl, hadj⟩
              · exact Or.inl h
            · rintro (h | ⟨_, rfl, _⟩)
              · exact Or.inr h
              · exact Or.inl rfl
          · rw [vget_vset_ne _ _ (Ne.symm hxu)]
            simp [hxu]
        · have hnot : ¬ (ballIntersectionGraph b).Adj u v := fun hadj ↦
            hok (decide_eq_true (ballIntersectionGraph_adj.mp hadj).2)
          have ha' : acc' = acc := by simp [acc', hok]
          rw [ha']
          simp [hnot]
      have hacc'_sum : (∑ x : Fin n, (vget acc' x).length) ≤
          (∑ x : Fin n, (vget acc x).length) + 1 := by
        by_cases hok : ok = true
        · have ha' : acc' = vset acc u (v :: vget acc u) := by simp [acc', hok]
          rw [ha']
          have h1 : ∀ x : Fin n, (vget (vset acc u (v :: vget acc u)) x).length =
              (vget acc x).length + if x = u then 1 else 0 := by
            intro x
            by_cases hxu : x = u
            · subst hxu; simp [vget_vset_self]
            · simp [vget_vset_ne _ _ (Ne.symm hxu), hxu]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        · have ha' : acc' = acc := by simp [acc', hok]
          rw [ha']; omega
      refine ⟨fun x y ↦ ?_, ?_, ?_⟩
      · rw [hev, hmem, hacc'_mem]
        constructor
        · rintro ((h | ⟨rfl, rfl, hadj⟩) | ⟨rfl, hy, hadj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, List.mem_cons_self, hadj⟩
          · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ hy, hadj⟩
        · rintro (h | ⟨rfl, hy, hadj⟩)
          · exact Or.inl (Or.inl h)
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Or.inl (Or.inr ⟨rfl, rfl, hadj⟩)
            · exact Or.inr ⟨rfl, hy', hadj⟩
      · rw [hev]; simp only [List.length_cons]; omega
      · simp only [List.length_cons]; nlinarith

private theorem collectLeafPairsM_spec_and_cost {n Bd Br : ℕ} {E : Type*} [PseudoMetricSpace E]
    {b : Fin n → MetricBall E}
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br)
    (allVs us : List (Fin n)) (acc : Vector (List (Fin n)) n) :
    let out := (collectLeafPairsM distM radM allVs us acc).eval (RealOp.honest inp)
    (∀ x y, y ∈ vget out x ↔
      y ∈ vget acc x ∨ (x ∈ us ∧ y ∈ allVs ∧ (ballIntersectionGraph b).Adj x y)) ∧
    (∑ x : Fin n, (vget out x).length) ≤
      (∑ x : Fin n, (vget acc x).length) + us.length * allVs.length ∧
    (collectLeafPairsM distM radM allVs us acc).countQueries (RealOp.honest inp) ≤
      us.length * allVs.length * (Bd + 2 * Br + 3) := by
  induction us generalizing acc with
  | nil => simp [collectLeafPairsM]
  | cons u rest ih =>
    set acc1 := (collectPairsInnerM distM radM u allVs acc).eval (RealOp.honest inp)
    obtain ⟨h1_mem, h1_len, h1_cost⟩ :=
      collectPairsInnerM_spec_and_cost inp hd_ev hdB hr_ev hrB u allVs acc
    obtain ⟨h2_mem, h2_len, h2_cost⟩ := ih acc1
    have hev : (collectLeafPairsM distM radM allVs (u :: rest) acc).eval (RealOp.honest inp) =
        (collectLeafPairsM distM radM allVs rest acc1).eval (RealOp.honest inp) := by
      simp [collectLeafPairsM, acc1]
    have hcost : (collectLeafPairsM distM radM allVs (u :: rest) acc).countQueries
          (RealOp.honest inp) =
        (collectPairsInnerM distM radM u allVs acc).countQueries (RealOp.honest inp) +
          (collectLeafPairsM distM radM allVs rest acc1).countQueries (RealOp.honest inp) := by
      simp [collectLeafPairsM, acc1]
    refine ⟨fun x y ↦ ?_, ?_, ?_⟩
    · rw [hev, h2_mem, h1_mem]
      constructor
      · rintro ((h | ⟨rfl, hy, hadj⟩) | ⟨hx, hy, hadj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_self, hy, hadj⟩
        · exact Or.inr ⟨List.mem_cons_of_mem _ hx, hy, hadj⟩
      · rintro (h | ⟨hx, hy, hadj⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl (Or.inr ⟨rfl, hy, hadj⟩)
          · exact Or.inr ⟨hx', hy, hadj⟩
    · rw [hev]; simp only [List.length_cons, Nat.add_mul, one_mul]
      have h1' : (∑ x : Fin n, (vget acc1 x).length) ≤
          (∑ x : Fin n, (vget acc x).length) + allVs.length := h1_len
      omega
    · rw [hcost]; simp only [List.length_cons, Nat.add_mul, one_mul]; nlinarith

private theorem collectLeafEdgesM_spec_and_cost {n Bd Br : ℕ} {E : Type*} [PseudoMetricSpace E]
    {b : Fin n → MetricBall E} {P : SepParams} {U : Finset (Fin n)} {T : SepTree (Fin n)}
    (hT : IsSepHierarchyOn (ballIntersectionGraph b) P U T)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br)
    (acc : Vector (List (Fin n)) n) :
    let out := (collectLeafEdgesM distM radM T acc).eval (RealOp.honest inp)
    (∀ x y, y ∈ vget out x ↔
      y ∈ vget acc x ∨ (x ∈ U ∧ y ∈ U ∧ (ballIntersectionGraph b).Adj x y)) ∧
    (∑ x : Fin n, (vget out x).length) ≤ (∑ x : Fin n, (vget acc x).length) + T.leafPairSum ∧
    (collectLeafEdgesM distM radM T acc).countQueries (RealOp.honest inp) ≤
      T.nodeCount + T.leafPairSum * (Bd + 2 * Br + 3) := by
  induction hT generalizing acc with
  | @leaf U vs hnd hset _ =>
    obtain ⟨hmem, hlen, hcost⟩ :=
      collectLeafPairsM_spec_and_cost inp hd_ev hdB hr_ev hrB vs vs acc
    refine ⟨fun x y ↦ ?_, ?_, ?_⟩
    · simp only [collectLeafEdgesM, FreeM.eval_bind, hmem, ← hset, List.mem_toFinset]
    · simp only [collectLeafEdgesM, FreeM.eval_bind, SepTree.leafPairSum_leaf]
      exact hlen
    · simp only [collectLeafEdgesM, FreeM.countQueries_bind, cost_rStep,
        SepTree.nodeCount_leaf, SepTree.leafPairSum_leaf]
      omega
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep _ _ _ _ htl htr
      ihl ihr =>
    set acc1 := (collectLeafEdgesM distM radM tl acc).eval (RealOp.honest inp)
    obtain ⟨h1_mem, h1_len, h1_cost⟩ := ihl acc
    obtain ⟨h2_mem, h2_len, h2_cost⟩ := ihr acc1
    have hev : (collectLeafEdgesM distM radM (.node vs l r s tl tr) acc).eval (RealOp.honest inp) =
        (collectLeafEdgesM distM radM tr acc1).eval (RealOp.honest inp) := by
      simp [collectLeafEdgesM, acc1]
    have hcost : (collectLeafEdgesM distM radM (.node vs l r s tl tr) acc).countQueries
          (RealOp.honest inp) =
        1 + (collectLeafEdgesM distM radM tl acc).countQueries (RealOp.honest inp) +
          (collectLeafEdgesM distM radM tr acc1).countQueries (RealOp.honest inp) := by
      simp [collectLeafEdgesM, acc1]; omega
    refine ⟨fun x y ↦ ?_, ?_, ?_⟩
    · rw [hev, h2_mem, h1_mem]
      constructor
      · rintro ((h | ⟨hx, hy, hadj⟩) | ⟨hx, hy, hadj⟩)
        · exact Or.inl h
        · rw [← hunion]
          exact Or.inr ⟨by simp only [Finset.mem_union] at hx ⊢; tauto,
            by simp only [Finset.mem_union] at hy ⊢; tauto, hadj⟩
        · rw [← hunion]
          exact Or.inr ⟨by simp only [Finset.mem_union] at hx ⊢; tauto,
            by simp only [Finset.mem_union] at hy ⊢; tauto, hadj⟩
      · rintro (h | ⟨hx, hy, hadj⟩)
        · exact Or.inl (Or.inl h)
        · rw [← hunion] at hx hy
          simp only [Finset.mem_union] at hx hy
          rcases hx with (hxl | hxr) | hxs <;> rcases hy with (hyl | hyr) | hys
          · exact Or.inl (Or.inr ⟨Finset.mem_union_left _ hxl, Finset.mem_union_left _ hyl, hadj⟩)
          · exact absurd hadj (hsep x (List.mem_toFinset.mp hxl) y (List.mem_toFinset.mp hyr))
          · exact Or.inl (Or.inr ⟨Finset.mem_union_left _ hxl, Finset.mem_union_right _ hys, hadj⟩)
          · exact absurd hadj.symm (hsep y (List.mem_toFinset.mp hyl) x (List.mem_toFinset.mp hxr))
          · exact Or.inr ⟨Finset.mem_union_left _ hxr, Finset.mem_union_left _ hyr, hadj⟩
          · exact Or.inr ⟨Finset.mem_union_left _ hxr, Finset.mem_union_right _ hys, hadj⟩
          · exact Or.inl (Or.inr ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hyl, hadj⟩)
          · exact Or.inr ⟨Finset.mem_union_right _ hxs, Finset.mem_union_left _ hyr, hadj⟩
          · exact Or.inl (Or.inr ⟨Finset.mem_union_right _ hxs, Finset.mem_union_right _ hys, hadj⟩)
    · rw [hev, SepTree.leafPairSum_node]
      have h1' : (∑ x : Fin n, (vget acc1 x).length) ≤
          (∑ x : Fin n, (vget acc x).length) + tl.leafPairSum := h1_len
      omega
    · rw [hcost, SepTree.nodeCount_node, SepTree.leafPairSum_node, Nat.add_mul]; omega

private theorem dedupListM_spec_and_cost {n : ℕ} (stamp : ℕ) (xs : List (Fin n))
    (seen : Vector ℕ n) (acc : List (Fin n))
    (hseen_le : ∀ w, vget seen w ≤ stamp)
    (hseen_iff : ∀ w, vget seen w = stamp ↔ w ∈ acc)
    (hacc_nd : acc.Nodup) :
    let out := (dedupListM (R := ℝ) (Q := Q) stamp xs seen acc).eval (RealOp.honest inp)
    (∀ w, vget out.1 w ≤ stamp) ∧
    out.2.Nodup ∧
    (∀ w, w ∈ out.2 ↔ w ∈ acc ∨ w ∈ xs) ∧
    (dedupListM (R := ℝ) (Q := Q) stamp xs seen acc).countQueries (RealOp.honest inp) =
      xs.length := by
  induction xs generalizing seen acc with
  | nil =>
    simp only [dedupListM, FreeM.eval_pure, FreeM.countQueries_pure, List.length_nil]
    exact ⟨hseen_le, hacc_nd, fun w ↦ by simp, trivial⟩
  | cons v rest ih =>
    by_cases hst : vget seen v = stamp
    · have hv_acc : v ∈ acc := (hseen_iff v).mp hst
      obtain ⟨hle, hnd, hmem, hcost⟩ := ih seen acc hseen_le hseen_iff hacc_nd
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dedupListM, hst] using hle
      · simpa [dedupListM, hst] using hnd
      · intro w
        simp only [dedupListM, FreeM.eval_bind, ite_eq_left hst, hmem, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hv_acc
          · exact Or.inr h
      · simp only [dedupListM, FreeM.countQueries_bind, cost_rStep, ite_eq_left hst,
          hcost, List.length_cons]
        omega
    · have hv_not : v ∉ acc := fun h ↦ hst ((hseen_iff v).mpr h)
      have hseen'_le : ∀ w, vget (vset seen v stamp) w ≤ stamp := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp [vget_vset_self]
        · rw [vget_vset_ne _ _ (Ne.symm hwv)]; exact hseen_le w
      have hseen'_iff : ∀ w, vget (vset seen v stamp) w = stamp ↔ w ∈ v :: acc := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp [vget_vset_self]
        · rw [vget_vset_ne _ _ (Ne.symm hwv), List.mem_cons, hseen_iff w]
          simp [hwv]
      obtain ⟨hle, hnd, hmem, hcost⟩ := ih (vset seen v stamp) (v :: acc) hseen'_le hseen'_iff
        (List.nodup_cons.mpr ⟨hv_not, hacc_nd⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dedupListM, hst] using hle
      · simpa [dedupListM, hst] using hnd
      · intro w
        simp only [dedupListM, FreeM.eval_bind, ite_eq_right hst, hmem, List.mem_cons]
        tauto
      · simp only [dedupListM, FreeM.countQueries_bind, cost_rStep, ite_eq_right hst,
          hcost, List.length_cons]
        omega

private theorem dedupAdjM_spec_and_cost {n : ℕ} (rawAdj : Vector (List (Fin n)) n) :
    let out := (dedupAdjM (R := ℝ) (Q := Q) rawAdj).eval (RealOp.honest inp)
    (∀ u, (vget out u).Nodup) ∧
    (∀ u v, v ∈ vget out u ↔ v ∈ vget rawAdj u) ∧
    (dedupAdjM (R := ℝ) (Q := Q) rawAdj).countQueries (RealOp.honest inp) =
      n + ∑ u : Fin n, (vget rawAdj u).length := by
  let step : Fin n → (Vector ℕ n × Vector (List (Fin n)) n) →
      RealM ℝ Q (Vector ℕ n × Vector (List (Fin n)) n) := fun u st ↦ do
    let p ← dedupListM (u.val + 1) (vget rawAdj u) st.1 []
    pure (p.1, vset st.2 u p.2)
  have hloop : ∀ (k : ℕ) (hk : k ≤ n),
      let res := (forFinAux n step k hk
        (Vector.replicate n 0, Vector.replicate n [])).eval (RealOp.honest inp)
      (∀ w, vget res.1 w ≤ k) ∧
      (∀ u : Fin n, u.val < k → (vget res.2 u).Nodup ∧
        ∀ v, v ∈ vget res.2 u ↔ v ∈ vget rawAdj u) ∧
      (forFinAux n step k hk
        (Vector.replicate n 0, Vector.replicate n [])).countQueries (RealOp.honest inp) =
        k + ∑ u : Fin n, if u.val < k then (vget rawAdj u).length else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [eval_forFinAux_zero, countQueries_forFinAux_zero, Nat.not_lt_zero, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
      exact ⟨fun w ↦ by simp [vget], fun u hu ↦ by simp at hu, trivial⟩
    | succ k ih =>
      obtain ⟨hle, hdone, hcost⟩ := ih (Nat.le_of_succ_le hk)
      set prev := (forFinAux n step k (Nat.le_of_succ_le hk)
        (Vector.replicate n 0, Vector.replicate n [])).eval (RealOp.honest inp)
      have hseen_le : ∀ w, vget prev.1 w ≤ k + 1 := fun w ↦ (hle w).trans (Nat.le_succ k)
      have hseen_iff : ∀ w, vget prev.1 w = k + 1 ↔ w ∈ ([] : List (Fin n)) := fun w ↦ by
        simp only [List.not_mem_nil, iff_false]
        have := hle w; omega
      obtain ⟨h1_le, h1_nd, h1_mem, h1_cost⟩ :=
        dedupListM_spec_and_cost inp (k + 1) (vget rawAdj ⟨k, hk⟩) prev.1 [] hseen_le hseen_iff
          List.nodup_nil
      have hev : (forFinAux n step (k + 1) hk
            (Vector.replicate n 0, Vector.replicate n [])).eval (RealOp.honest inp) =
          ((dedupListM (R := ℝ) (Q := Q) (k + 1) (vget rawAdj ⟨k, hk⟩) prev.1 []).eval
              (RealOp.honest inp) |>.1,
            vset prev.2 ⟨k, hk⟩
              ((dedupListM (R := ℝ) (Q := Q) (k + 1) (vget rawAdj ⟨k, hk⟩) prev.1 []).eval
                (RealOp.honest inp) |>.2)) := by
        rw [eval_forFinAux_succ]
        simp [step, prev]
      refine ⟨?_, ?_, ?_⟩
      · rw [hev]; exact h1_le
      · intro u hu
        rw [hev]
        by_cases huk : u = ⟨k, hk⟩
        · subst huk
          rw [vget_vset_self]
          exact ⟨h1_nd, fun v ↦ by simpa using h1_mem v⟩
        · have hu_lt : u.val < k := by
            have : u.val ≠ k := fun h ↦ huk (Fin.ext h)
            omega
          rw [vget_vset_ne _ _ (Ne.symm huk)]
          exact hdone u hu_lt
      · have hsum_step : (∑ u : Fin n, if u.val < k + 1 then (vget rawAdj u).length else 0) =
            (∑ u : Fin n, if u.val < k then (vget rawAdj u).length else 0) +
              (vget rawAdj ⟨k, hk⟩).length := by
          have hsplit : ∀ u : Fin n,
              (if u.val < k + 1 then (vget rawAdj u).length else 0) =
              (if u.val < k then (vget rawAdj u).length else 0) +
              (if u = ⟨k, hk⟩ then (vget rawAdj u).length else 0) := by
            intro u
            by_cases h1 : u.val < k
            · have hne : u ≠ ⟨k, hk⟩ := fun h ↦ by
                have := congrArg Fin.val h; dsimp only at this; omega
              have h2 : u.val < k + 1 := by omega
              simp [h1, h2, hne]
            · by_cases heq : u = ⟨k, hk⟩
              · subst heq; simp
              · have h2 : ¬ u.val < k + 1 := fun hlt ↦ heq (Fin.ext (by dsimp only; omega))
                simp [h1, h2, heq]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [countQueries_forFinAux_succ, hcost]
        have hstep_cost : (step ⟨k, hk⟩ prev).countQueries (RealOp.honest inp) =
            (vget rawAdj ⟨k, hk⟩).length := by
          simp only [step, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero, h1_cost]
        change k + (∑ u : Fin n, if u.val < k then (vget rawAdj u).length else 0) + 1 +
          (step ⟨k, hk⟩ prev).countQueries (RealOp.honest inp) = _
        rw [hstep_cost, hsum_step]
        omega
  obtain ⟨_, hdone, hcost⟩ := hloop n le_rfl
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_, ?_⟩
  · simp only [dedupAdjM, FreeM.eval_bind, FreeM.eval_pure]
    change (vget ((forFinM n (Vector.replicate n 0, Vector.replicate n []) step).eval
      (RealOp.honest inp)).2 u).Nodup
    rw [eval_forFinM]
    exact (hdone u u.isLt).1
  · simp only [dedupAdjM, FreeM.eval_bind, FreeM.eval_pure]
    change v ∈ vget ((forFinM n (Vector.replicate n 0, Vector.replicate n []) step).eval
      (RealOp.honest inp)).2 u ↔ v ∈ vget rawAdj u
    rw [eval_forFinM]
    exact (hdone u u.isLt).2 v
  · simp only [dedupAdjM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    change (forFinM n (Vector.replicate n 0, Vector.replicate n []) step).countQueries
      (RealOp.honest inp) = _
    rw [countQueries_forFinM, hcost]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ by simp [u.isLt]

/-- Explicit `O(n log n)` cost constant for `buildOverlapGraphM`. -/
noncomputable def buildOverlapGraphConst (d K ply Bc Bd Br : ℕ) (hK : 5 ≤ K) : ℝ :=
  let P := geoSepParams d K ply hK
  let Cstep := geoSepStepConst d K (max 1 ply) Bc Bd Br + 2
  (2 / Real.log 2) * P.linConst 1 0 1 +
    Cstep * P.linConst 1 0 0 * (1 / (-Real.log P.s') + 2 / Real.log 2) +
    (1 / Real.log 2) * ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 +
    (1 / Real.log 2 + 2)

theorem buildOverlapGraphConst_nonneg (d K ply Bc Bd Br : ℕ) (hK : 5 ≤ K) :
    0 ≤ buildOverlapGraphConst d K ply Bc Bd Br hK := by
  unfold buildOverlapGraphConst
  have hstep_nn := geoSepStepConst_nonneg d K (max 1 ply) Bc Bd Br
  set P := geoSepParams d K ply hK
  have h1 : 0 ≤ P.linConst 1 0 1 := P.linConst_nonneg (by norm_num) le_rfl (by norm_num)
  have h2 : 0 ≤ P.linConst 1 0 0 := P.linConst_nonneg (by norm_num) le_rfl le_rfl
  have h3 : 0 < -Real.log P.s' := neg_pos.mpr (Real.log_neg P.s'_pos P.s'_lt_one)
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h5 : 0 < geoSepAlpha d (max 1 ply) := geoSepAlpha_pos d (max 1 ply)
  positivity

/-- Full specification and `O(n log n)` Real-RAM complexity of `buildOverlapGraphM` in any
`CoordSpace d E`. -/
theorem buildOverlapGraphM_spec_and_cost {n d ply Bc Bd Br : ℕ}
    (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply) (hpos : ∀ i, 0 < (b i).radius)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br) :
    let P := geoSepParams d CS.gridK ply CS.five_le_gridK
    let res := (buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).eval (RealOp.honest inp)
    IsSepHierarchy (ballIntersectionGraph b) P res.1 ∧
    (∀ u, (vget res.2 u).Nodup) ∧
    (∀ u v, v ∈ vget res.2 u ↔ (ballIntersectionGraph b).Adj u v) ∧
    ((buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries
      (RealOp.honest inp) : ℝ) ≤
      buildOverlapGraphConst d CS.gridK ply Bc Bd Br CS.five_le_gridK *
        ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1) := by
  intro P
  have hfin_len : (List.finRange n).length = n := List.length_finRange
  have hfin_nd : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_set : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  obtain ⟨hT_on, hT_cost⟩ := buildGeoSepTreeAuxM_spec_and_cost inp hd CS hply hpos
    hc hcB hd_ev hdB hr_ev hrB n (List.finRange n) hfin_len.le hfin_nd
  rw [hfin_set] at hT_on
  set T := (buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM n (List.finRange n)).eval
    (RealOp.honest inp)
  set raw := (collectLeafEdgesM distM radM T (Vector.replicate n [])).eval (RealOp.honest inp)
  obtain ⟨hraw_mem, hraw_sum, hraw_cost⟩ :=
    collectLeafEdgesM_spec_and_cost inp hT_on hd_ev hdB hr_ev hrB (Vector.replicate n [])
  obtain ⟨hadj_nd, hadj_mem, hadj_cost⟩ := dedupAdjM_spec_and_cost inp raw
  have hinit_sum : (∑ x : Fin n, (vget (Vector.replicate n ([] : List (Fin n))) x).length) = 0 := by
    simp [vget]
  rw [hinit_sum, zero_add] at hraw_sum
  have hT_sz : T.size = n := by simpa [Fintype.card_fin] using hT_on.size_eq_card
  have hev : (buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).eval (RealOp.honest inp) =
      (T, (dedupAdjM (R := ℝ) (Q := Q) raw).eval (RealOp.honest inp)) := by
    simp [buildOverlapGraphM, buildGeoSepTreeM, T, raw]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev]; exact isSepHierarchy_iff.mpr hT_on
  · rw [hev]; exact hadj_nd
  · intro u v
    rw [hev, hadj_mem, hraw_mem]
    simp [vget]
  · have hcost_eq :
        (buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries
          (RealOp.honest inp) =
        (buildGeoSepTreeAuxM P.p₀ CS.gridK CS.MU coordM distM radM n (List.finRange n)).countQueries
          (RealOp.honest inp) +
        (collectLeafEdgesM distM radM T (Vector.replicate n [])).countQueries (RealOp.honest inp) +
        (dedupAdjM (R := ℝ) (Q := Q) raw).countQueries (RealOp.honest inp) := by
      simp only [buildOverlapGraphM, buildGeoSepTreeM, FreeM.countQueries_bind,
        FreeM.countQueries_pure, add_zero]
      ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_ge : Real.log 2 ≤ Real.log (max 2 (n : ℝ)) :=
      Real.log_le_log (by norm_num) (le_max_left _ _)
    have hlog_pos : 0 < Real.log (max 2 (n : ℝ)) := lt_of_lt_of_le hlog2_pos hlog_ge
    have hn_le_nlog : (n : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by
      have h1 : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * Real.log (max 2 (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg n)
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hlog2_pos.le)
      have hrew : (1 / Real.log 2) * ((n : ℝ) * Real.log 2) = (n : ℝ) := by
        field_simp [hlog2_pos.ne']
      linarith
    have hnode := sepTree_nodeCount_le hT_on
    have hpair := sepTree_leafPairSum_le hT_on
    rw [hT_sz] at hnode hpair
    have hlin101_nn : 0 ≤ P.linConst 1 0 1 := P.linConst_nonneg (by norm_num) le_rfl (by norm_num)
    have hlin100_nn : 0 ≤ P.linConst 1 0 0 := P.linConst_nonneg (by norm_num) le_rfl le_rfl
    have hneg_log_pos : 0 < -Real.log P.s' := neg_pos.mpr (Real.log_neg P.s'_pos P.s'_lt_one)
    have hCstep_nn : 0 ≤ geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2 := by
      have := geoSepStepConst_nonneg d CS.gridK (max 1 ply) Bc Bd Br
      linarith
    have hvs_bd : (T.vertsSum : ℝ) ≤
        P.linConst 1 0 0 * (1 / (-Real.log P.s') + 2 / Real.log 2) *
          ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by
      by_cases hn0 : n = 0
      · subst hn0
        have hlv_le := sepTree_leafVertSum_le hT_on
        rw [hT_sz, Nat.cast_zero, mul_zero] at hlv_le
        have hlv0 : T.leafVertSum = 0 := by
          exact_mod_cast le_antisymm hlv_le (Nat.cast_nonneg _)
        have hvs0 : T.vertsSum = 0 := by
          have h1 := sepTree_vertsSum_le_depth_mul_leafVertSum hT_on
          rw [hlv0, mul_zero] at h1
          omega
        rw [hvs0, Nat.cast_zero]; simp
      · have hn1 : 1 ≤ T.size := by rw [hT_sz]; omega
        have hvn := sepTree_vertsSum_le_nlogn hT_on hn1
        rw [hT_sz] at hvn
        have hlog_le : Real.log (n : ℝ) ≤ Real.log (max 2 (n : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (le_max_right _ _)
        have hdiv1 : Real.log (n : ℝ) / (-Real.log P.s') ≤
            (1 / (-Real.log P.s')) * Real.log (max 2 (n : ℝ)) := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hlog_le hneg_log_pos.le
        have hdiv2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (max 2 (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ge (div_nonneg (by norm_num : (0 : ℝ) ≤ 2)
            hlog2_pos.le)
          have hrew : 2 / Real.log 2 * Real.log 2 = 2 := by field_simp [hlog2_pos.ne']
          linarith
        have hbr : Real.log (n : ℝ) / (-Real.log P.s') + 2 ≤
            (1 / (-Real.log P.s') + 2 / Real.log 2) * Real.log (max 2 (n : ℝ)) := by linarith
        have hmul1 := mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg n)
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 hlin100_nn
        calc
          (T.vertsSum : ℝ)
              ≤ P.linConst 1 0 0 * ((Real.log (n : ℝ) / (-Real.log P.s') + 2) * (n : ℝ)) := hvn
          _ ≤ P.linConst 1 0 0 *
              ((1 / (-Real.log P.s') + 2 / Real.log 2) * Real.log (max 2 (n : ℝ)) * (n : ℝ)) :=
            hmul2
          _ = P.linConst 1 0 0 * (1 / (-Real.log P.s') + 2 / Real.log 2) *
              ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by ring
    have hraw_c : ((collectLeafEdgesM distM radM T (Vector.replicate n [])).countQueries
        (RealOp.honest inp) : ℝ) ≤
        (T.nodeCount : ℝ) + (T.leafPairSum : ℝ) * ((Bd + 2 * Br + 3 : ℕ) : ℝ) := by
      exact_mod_cast hraw_cost
    have hadj_c : ((dedupAdjM (R := ℝ) (Q := Q) raw).countQueries (RealOp.honest inp) : ℝ) ≤
        (n : ℝ) + (T.leafPairSum : ℝ) := by
      have hraw_sum' : (∑ u : Fin n, (vget raw u).length) ≤ T.leafPairSum := hraw_sum
      have h1 : (dedupAdjM (R := ℝ) (Q := Q) raw).countQueries (RealOp.honest inp) ≤
          n + T.leafPairSum := by omega
      exact_mod_cast h1
    have htot : ((buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries
        (RealOp.honest inp) : ℝ) ≤
        2 * (T.nodeCount : ℝ) +
          (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * (T.vertsSum : ℝ) +
          ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (T.leafPairSum : ℝ) + (n : ℝ) := by
      have hcast : ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (T.leafPairSum : ℝ) =
          (T.leafPairSum : ℝ) * ((Bd + 2 * Br + 3 : ℕ) : ℝ) + (T.leafPairSum : ℝ) := by
        push_cast; ring
      rw [hcost_eq, Nat.cast_add, Nat.cast_add, hcast]
      linarith only [hT_cost, hraw_c, hadj_c]
    have hnl_nn : 0 ≤ (n : ℝ) * Real.log (max 2 (n : ℝ)) := by positivity
    have ht1 : 2 * (T.nodeCount : ℝ) ≤
        (2 / Real.log 2) * P.linConst 1 0 1 * ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1) + 2 := by
      have h4 : 2 * (P.linConst 1 0 1 * (n : ℝ)) ≤
          (2 / Real.log 2) * P.linConst 1 0 1 * ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hn_le_nlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
          hlin101_nn)
        have hrew1 : 2 * P.linConst 1 0 1 * (1 / Real.log 2 * ((n : ℝ) * Real.log (max 2 (n : ℝ))))
            = (2 / Real.log 2) * P.linConst 1 0 1 * ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by ring
        linarith
      have hc_nn : 0 ≤ (2 / Real.log 2) * P.linConst 1 0 1 := by positivity
      nlinarith
    have ht2 : (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * (T.vertsSum : ℝ) ≤
        (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * P.linConst 1 0 0 *
          (1 / (-Real.log P.s') + 2 / Real.log 2) * ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hvs_bd hCstep_nn
      have hcoef_nn : 0 ≤ (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) *
          P.linConst 1 0 0 * (1 / (-Real.log P.s') + 2 / Real.log 2) := by positivity
      calc
        (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * (T.vertsSum : ℝ)
            ≤ (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) *
              (P.linConst 1 0 0 * (1 / (-Real.log P.s') + 2 / Real.log 2) *
                ((n : ℝ) * Real.log (max 2 (n : ℝ)))) := h1
        _ = (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * P.linConst 1 0 0 *
              (1 / (-Real.log P.s') + 2 / Real.log 2) * ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hcoef_nn
    have ht3 : ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (T.leafPairSum : ℝ) ≤
        (1 / Real.log 2) * ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 *
          ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1) := by
      have h1 : ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (T.leafPairSum : ℝ) ≤
          (((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg (Bd + 2 * Br + 4))
        linarith
      have hcoef_nn : 0 ≤ ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 := by
        positivity
      have h2 := mul_le_mul_of_nonneg_left hn_le_nlog hcoef_nn
      have hrew : ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 *
          (1 / Real.log 2 * ((n : ℝ) * Real.log (max 2 (n : ℝ)))) =
          (1 / Real.log 2) * ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 *
            ((n : ℝ) * Real.log (max 2 (n : ℝ))) := by ring
      have hc3_nn : 0 ≤ (1 / Real.log 2) * ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) *
          P.linConst 1 0 0 := by positivity
      nlinarith
    have ht4 : (n : ℝ) + 2 ≤ (1 / Real.log 2 + 2) * ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1) := by
      have hinv_nn : 0 ≤ 1 / Real.log 2 := div_nonneg zero_le_one hlog2_pos.le
      nlinarith
    unfold buildOverlapGraphConst
    change ((buildOverlapGraphM P.p₀ CS.gridK CS.MU coordM distM radM).countQueries
        (RealOp.honest inp) : ℝ) ≤
      ((2 / Real.log 2) * P.linConst 1 0 1 +
        (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 2) * P.linConst 1 0 0 *
          (1 / (-Real.log P.s') + 2 / Real.log 2) +
        (1 / Real.log 2) * ((Bd + 2 * Br + 4 : ℕ) : ℝ) * (P.p₀ : ℝ) * P.linConst 1 0 0 +
        (1 / Real.log 2 + 2)) * ((n : ℝ) * Real.log (max 2 (n : ℝ)) + 1)
    linarith only [htot, ht1, ht2, ht3, ht4]

/-- Specification and linear query cost of `geoSepRootM` for all `n : ℕ`. -/
theorem geoSepRootM_spec_and_cost {n d ply Bc Bd Br : ℕ}
    (hd : 1 ≤ d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (CS : CoordSpace d E)
    {b : Fin n → MetricBall E} (hply : ballPly b ≤ ply) (hpos : ∀ i, 0 < (b i).radius)
    {coordM : Fin n → Fin d → RealM ℝ Q ℝ}
    (hc : ∀ v a, (coordM v a).eval (RealOp.honest inp) = CS.equiv (b v).center a)
    (hcB : ∀ v a, (coordM v a).countQueries (RealOp.honest inp) ≤ Bc)
    {distM : Fin n → Fin n → RealM ℝ Q ℝ}
    (hd_ev : ∀ u v, (distM u v).eval (RealOp.honest inp) = dist (b u).center (b v).center)
    (hdB : ∀ u v, (distM u v).countQueries (RealOp.honest inp) ≤ Bd)
    {radM : Fin n → RealM ℝ Q ℝ}
    (hr_ev : ∀ v, (radM v).eval (RealOp.honest inp) = (b v).radius)
    (hrB : ∀ v, (radM v).countQueries (RealOp.honest inp) ≤ Br) :
    let S := (geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).eval
      (RealOp.honest inp)
    S.Nodup ∧
    IsSeparator (ballIntersectionGraph b) (geoSepBalance d CS.gridK) S.toFinset ∧
    (S.toFinset.card : ℝ) ≤ geoSepAlpha d (max 1 ply) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
    ((geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).countQueries
      (RealOp.honest inp) : ℝ) ≤
      (geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br + 1) * ((n : ℝ) + 1) := by
  by_cases hsmall : n ≤ 2 * max 1 ply
  · have hev : (geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).eval
        (RealOp.honest inp) = List.finRange n := by
      simp [geoSepRootM, hsmall]
    have hcost : (geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).countQueries
        (RealOp.honest inp) = 1 := by
      simp [geoSepRootM, hsmall]
    have hfin_set : (List.finRange n).toFinset = Finset.univ := by
      ext x; simp
    have hsep : IsSeparator (ballIntersectionGraph b) (geoSepBalance d CS.gridK) Finset.univ := by
      rw [isSeparator_iff]
      refine ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (geoSepBalance_pos CS.five_le_gridK).le (Nat.cast_nonneg _)
      · simp only [Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (geoSepBalance_pos CS.five_le_gridK).le (Nat.cast_nonneg _)
    have hcard_le : ((List.finRange n).toFinset.card : ℝ) ≤
        geoSepAlpha d (max 1 ply) * (n : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      rw [hfin_set, Finset.card_univ, Fintype.card_fin]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.cast_zero]
        exact mul_nonneg (geoSepAlpha_pos d (max 1 ply)).le (Real.rpow_nonneg le_rfl _)
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hexp_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
          linarith
        have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.one_le_rpow hn1 hexp_nn
        have hα_ge : (2 * ((max 1 ply : ℕ) : ℝ)) ≤ geoSepAlpha d (max 1 ply) :=
          geoSepAlpha_ge_two_mul d (max 1 ply)
        have hn_le : (n : ℝ) ≤ 2 * ((max 1 ply : ℕ) : ℝ) := by exact_mod_cast hsmall
        have hα_pos := geoSepAlpha_pos d (max 1 ply)
        nlinarith
    have hC_nn : 0 ≤ geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br :=
      geoSepStepConst_nonneg d CS.gridK (max 1 ply) Bc Bd Br
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev]; exact List.nodup_finRange n
    · rw [hev, hfin_set]; exact hsep
    · rw [hev]; exact hcard_le
    · rw [hcost, Nat.cast_one]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
  · have hbig : 2 * max 1 ply < (List.finRange n).length := by
      rw [List.length_finRange]; omega
    have hply_max : ballPly b ≤ max 1 ply := hply.trans (le_max_right 1 ply)
    have hstep := geoSepStepM_spec_and_cost inp hd (le_max_left 1 ply) CS hply_max hpos
      hc hcB hd_ev hdB hr_ev hrB (List.nodup_finRange n) hbig
    set res := (geoSepStepM CS.gridK CS.MU coordM distM radM (List.finRange n)).eval
      (RealOp.honest inp)
    obtain ⟨hL_nd, hR_nd, hS_nd, hLR, hLS, hRS, hunion, hno_edge, hL_bal, hR_bal, hS_bd,
      hcost_step⟩ := hstep
    have hfin_set : (List.finRange n).toFinset = Finset.univ := by
      ext x; simp
    rw [hfin_set] at hunion
    rw [List.length_finRange] at hL_bal hR_bal hS_bd hcost_step
    have hev : (geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).eval
        (RealOp.honest inp) = res.2.2 := by
      simp [geoSepRootM, hsmall, res]
    have hcost_eq : (geoSepRootM (2 * max 1 ply) CS.gridK CS.MU coordM distM radM).countQueries
        (RealOp.honest inp) =
        1 + (geoSepStepM CS.gridK CS.MU coordM distM radM (List.finRange n)).countQueries
          (RealOp.honest inp) := by
      simp [geoSepRootM, hsmall]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hev]; exact hS_nd
    · rw [hev, isSeparator_iff]
      refine ⟨res.1.toFinset, res.2.1.toFinset, hLR, hLS, hRS, hunion, ?_, ?_, ?_⟩
      · intro u hu v hv
        exact hno_edge u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
      · rw [List.toFinset_card_of_nodup hL_nd, Fintype.card_fin]; exact hL_bal
      · rw [List.toFinset_card_of_nodup hR_nd, Fintype.card_fin]; exact hR_bal
    · rw [hev, List.toFinset_card_of_nodup hS_nd]; exact hS_bd
    · rw [hcost_eq, Nat.cast_add, Nat.cast_one]
      have hC_nn : 0 ≤ geoSepStepConst d CS.gridK (max 1 ply) Bc Bd Br :=
        geoSepStepConst_nonneg d CS.gridK (max 1 ply) Bc Bd Br
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith

end BuildProofs

end Papers.arxiv_1607_02184
