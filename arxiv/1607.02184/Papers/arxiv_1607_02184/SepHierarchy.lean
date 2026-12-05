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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1607_02184.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separator Hierarchies and Recurrence Bounds

Formalizes separator hierarchies (`SepTree`, `IsSepHierarchy`) for graphs with `O(p^c)`-size
balanced `s`-separators (`0 < s < 1`, `0 < c < 1`), corresponding to Section 6.2
(`main.tex:388-441`) and the doubling remark for bipartite double covers (`main.tex:493`).

Because the divide-and-conquer matching algorithm recurses on the induced subgraphs `G[L ∪ S]`
and `G[R ∪ S]` rather than `L` and `R` (`main.tex:412`), each internal node of `SepTree` splits
its vertex set `U` into disjoint `L, R, S` and recurses onto `L ∪ S` and `R ∪ S`.

## Main definitions

* `SepTree`: explicit binary separator tree storing vertex lists at leaves and `(L, R, S)` splits
  at internal nodes.
* `SepParams`: validated separator hierarchy parameters `(α, s, c, p₀)` with `0 < s < 1`,
  `0 < c < 1`, `0 < α`, `1 ≤ p₀`, and the shrinking threshold `α * p₀^c ≤ ((1 - s) / 2) * p₀`.
* `IsSepHierarchyOn`, `IsSepHierarchy`: soundness predicate for a separator hierarchy of `G`.
* `doubleSepTree`: lifts a separator hierarchy of `G` to `bipartiteDoubleCover G`
  (`main.tex:493`).

## Main results

* `sepTree_linear_bound`: concavity-potential proof (`Φ(p) = C p - D p^β`, `β = (1 + c) / 2`)
  bounding total leaf sizes, separator sizes, node counts, and leaf pair counts by `O(n)`.
* `sepTree_cut_bound`: top-down threshold-`r` cut bound
  `#(leaves_r) + ∑_{|V| > r} |S| ≤ 1 + C n / r^{1-c}`.
* `sepTree_matching_recurrence_le`: `O(n^{1+c})` bound on `∑_w |S_w| · |V_w|` for Lemma 17.
* `sepTree_adj_in_some_leaf`: every edge of `G` lies in at least one leaf of `T`.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset

/-! ### Separator Tree & Validated Parameters -/

/-- Explicit binary separator tree whose internal nodes partition a vertex subset `verts` into
disjoint `leftOnly`, `rightOnly`, `sep` and recurse onto `leftOnly ∪ sep` and
`rightOnly ∪ sep` (`main.tex:412`). -/
inductive SepTree (V : Type) where
  | leaf (verts : List V)
  | node (verts leftOnly rightOnly sep : List V) (left right : SepTree V)

namespace SepTree

variable {V : Type}

/-- Vertex list stored at the root of `T`. -/
def verts : SepTree V → List V
  | .leaf vs => vs
  | .node vs _ _ _ _ _ => vs

/-- Number of vertices at the root of `T`. -/
def size (T : SepTree V) : ℕ :=
  T.verts.length

/-- Total number of nodes (leaves + internal nodes) in `T`. -/
def nodeCount : SepTree V → ℕ
  | .leaf _ => 1
  | .node _ _ _ _ l r => 1 + l.nodeCount + r.nodeCount

/-- Sum of vertex counts over all leaves of `T`. -/
def leafVertSum : SepTree V → ℕ
  | .leaf vs => vs.length
  | .node _ _ _ _ l r => l.leafVertSum + r.leafVertSum

/-- Sum of squared vertex counts over all leaves of `T`. -/
def leafPairSum : SepTree V → ℕ
  | .leaf vs => vs.length * vs.length
  | .node _ _ _ _ l r => l.leafPairSum + r.leafPairSum

/-- Sum of separator sizes over all internal nodes of `T`. -/
def sepSum : SepTree V → ℕ
  | .leaf _ => 0
  | .node _ _ _ s l r => s.length + l.sepSum + r.sepSum

/-- Height (maximum leaf depth) of `T`. -/
def height : SepTree V → ℕ
  | .leaf _ => 0
  | .node _ _ _ _ l r => 1 + max l.height r.height

/-- Sum of `|S_w| * |V_w|` over all internal nodes of `T` (Lemma 17 work sum). -/
def sepTimesSizeSum : SepTree V → ℕ
  | .leaf _ => 0
  | .node vs _ _ s l r => s.length * vs.length + l.sepTimesSizeSum + r.sepTimesSizeSum

/-- Number of maximal subtrees of `T` of size `≤ r` (leaves of the top-down `r`-truncation). -/
def truncLeafCount (r : ℕ) : SepTree V → ℕ
  | .leaf _ => 1
  | .node vs _ _ _ l r' =>
    if vs.length ≤ r then 1 else l.truncLeafCount r + r'.truncLeafCount r

/-- Sum of separator sizes over internal nodes of size strictly greater than `r`. -/
def truncSepSum (r : ℕ) : SepTree V → ℕ
  | .leaf _ => 0
  | .node vs _ _ s l r' =>
    if vs.length ≤ r then 0 else s.length + l.truncSepSum r + r'.truncSepSum r

/-- Weighted tree cost charging `leafW * |V_ℓ|` at leaves and `nodeW * |V_w|^c + constW` at
internal nodes. -/
noncomputable def weightedCost (leafW nodeW constW c : ℝ) : SepTree V → ℝ
  | .leaf vs => leafW * (vs.length : ℝ)
  | .node vs _ _ _ l r =>
    nodeW * (vs.length : ℝ) ^ c + constW + l.weightedCost leafW nodeW constW c +
      r.weightedCost leafW nodeW constW c

/-- Map a function over all vertex lists in a separator tree. -/
def map {W : Type} (f : V → W) : SepTree V → SepTree W
  | .leaf vs => .leaf (vs.map f)
  | .node vs l r s tl tr => .node (vs.map f) (l.map f) (r.map f) (s.map f) (tl.map f) (tr.map f)

/-- Double every vertex list in `T` to lift a separator hierarchy from `G` to `2G`
(`main.tex:493`). -/
def double (T : SepTree V) : SepTree (V ⊕ V) :=
  match T with
  | .leaf vs => .leaf (vs.map Sum.inl ++ vs.map Sum.inr)
  | .node vs l r s tl tr =>
    .node (vs.map Sum.inl ++ vs.map Sum.inr)
      (l.map Sum.inl ++ l.map Sum.inr)
      (r.map Sum.inl ++ r.map Sum.inr)
      (s.map Sum.inl ++ s.map Sum.inr)
      tl.double tr.double

@[simp] theorem verts_leaf (vs : List V) : (SepTree.leaf vs).verts = vs := by rfl
@[simp] theorem verts_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).verts = vs := by rfl
@[simp] theorem size_leaf (vs : List V) : (SepTree.leaf vs).size = vs.length := by rfl
@[simp] theorem size_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).size = vs.length := by rfl
@[simp] theorem nodeCount_leaf (vs : List V) : (SepTree.leaf vs).nodeCount = 1 := by rfl
@[simp] theorem nodeCount_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).nodeCount = 1 + tl.nodeCount + tr.nodeCount := by rfl
@[simp] theorem leafVertSum_leaf (vs : List V) :
    (SepTree.leaf vs).leafVertSum = vs.length := by rfl
@[simp] theorem leafVertSum_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).leafVertSum = tl.leafVertSum + tr.leafVertSum := by rfl
@[simp] theorem leafPairSum_leaf (vs : List V) :
    (SepTree.leaf vs).leafPairSum = vs.length * vs.length := by rfl
@[simp] theorem leafPairSum_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).leafPairSum = tl.leafPairSum + tr.leafPairSum := by rfl
@[simp] theorem sepSum_leaf (vs : List V) : (SepTree.leaf vs).sepSum = 0 := by rfl
@[simp] theorem sepSum_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).sepSum = s.length + tl.sepSum + tr.sepSum := by rfl
@[simp] theorem double_leaf (vs : List V) :
    (SepTree.leaf vs).double = .leaf (vs.map Sum.inl ++ vs.map Sum.inr) := by rfl
@[simp] theorem double_node (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).double =
      .node (vs.map Sum.inl ++ vs.map Sum.inr) (l.map Sum.inl ++ l.map Sum.inr)
        (r.map Sum.inl ++ r.map Sum.inr) (s.map Sum.inl ++ s.map Sum.inr)
        tl.double tr.double := by rfl
@[simp] theorem map_leaf {W : Type} (f : V → W) (vs : List V) :
    (SepTree.leaf vs).map f = .leaf (vs.map f) := by rfl
@[simp] theorem map_node {W : Type} (f : V → W) (vs l r s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r s tl tr).map f =
      .node (vs.map f) (l.map f) (r.map f) (s.map f) (tl.map f) (tr.map f) := by rfl
@[simp] theorem truncLeafCount_leaf (r : ℕ) (vs : List V) :
    (SepTree.leaf vs).truncLeafCount r = 1 := by rfl
@[simp] theorem truncLeafCount_node (r : ℕ) (vs l r' s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r' s tl tr).truncLeafCount r =
      if vs.length ≤ r then 1 else tl.truncLeafCount r + tr.truncLeafCount r := by rfl
@[simp] theorem truncSepSum_leaf (r : ℕ) (vs : List V) :
    (SepTree.leaf vs).truncSepSum r = 0 := by rfl
@[simp] theorem truncSepSum_node (r : ℕ) (vs l r' s : List V) (tl tr : SepTree V) :
    (SepTree.node vs l r' s tl tr).truncSepSum r =
      if vs.length ≤ r then 0 else s.length + tl.truncSepSum r + tr.truncSepSum r := by rfl

theorem truncLeafCount_le_nodeCount (r : ℕ) (T : SepTree V) :
    T.truncLeafCount r ≤ T.nodeCount := by
  induction T with
  | leaf _ => exact le_rfl
  | node vs _ _ _ l r' ihl ihr =>
    simp only [SepTree.truncLeafCount, SepTree.nodeCount]
    split_ifs <;> omega

theorem truncSepSum_le_sepSum (r : ℕ) (T : SepTree V) :
    T.truncSepSum r ≤ T.sepSum := by
  induction T with
  | leaf _ => exact le_rfl
  | node vs _ _ s l r' ihl ihr =>
    simp only [SepTree.truncSepSum, SepTree.sepSum]
    split_ifs <;> omega

end SepTree

/-- Validated parameters `(α, s, c, p₀)` of a separator hierarchy (`0 < s < 1`, `0 < c < 1`,
`0 < α`, `1 ≤ p₀`), where `p₀` is large enough that `s · p + α · p^c ≤ ((1 + s) / 2) · p` for
all `p ≥ p₀`. -/
structure SepParams where
  /-- Separator-size leading constant `α > 0`. -/
  α : ℝ
  /-- Separator balance ratio `0 < s < 1`. -/
  s : ℝ
  /-- Separator exponent `0 < c < 1`. -/
  c : ℝ
  /-- Leaf-size threshold `p₀ ≥ 1`. -/
  p₀ : ℕ
  hα : 0 < α
  hs0 : 0 < s
  hs1 : s < 1
  hc0 : 0 < c
  hc1 : c < 1
  hp₀ : 1 ≤ p₀
  hshrink : α * (p₀ : ℝ) ^ c ≤ ((1 - s) / 2) * (p₀ : ℝ)

namespace SepParams

/-- Effective child-size contraction factor `s' = (1 + s) / 2 ∈ (s, 1)`. -/
noncomputable def s' (P : SepParams) : ℝ :=
  (1 + P.s) / 2

/-- Midpoint exponent `β = (1 + c) / 2 ∈ (c, 1)` used in the concavity potential. -/
noncomputable def β (P : SepParams) : ℝ :=
  (1 + P.c) / 2

/-- Strict concavity gain `γ = (s')^{β - 1} - 1 > 0`. -/
noncomputable def γ (P : SepParams) : ℝ :=
  P.s' ^ (P.β - 1) - 1

theorem s'_gt_s (P : SepParams) : P.s < P.s' := by
  unfold s'; linarith [P.hs1]

theorem s'_pos (P : SepParams) : 0 < P.s' := by
  unfold s'; linarith [P.hs0]

theorem s'_lt_one (P : SepParams) : P.s' < 1 := by
  unfold s'; linarith [P.hs1]

theorem β_gt_c (P : SepParams) : P.c < P.β := by
  unfold β; linarith [P.hc1]

theorem β_pos (P : SepParams) : 0 < P.β := by
  unfold β; linarith [P.hc0]

theorem β_lt_one (P : SepParams) : P.β < 1 := by
  unfold β; linarith [P.hc1]

theorem γ_pos (P : SepParams) : 0 < P.γ := by
  unfold γ
  have h1 : (1 : ℝ) < P.s' ^ (P.β - 1) := by
    have hlt : P.s' < 1 := P.s'_lt_one
    have hpos : 0 < P.s' := P.s'_pos
    have hexp : 0 < 1 - P.β := by linarith [P.β_lt_one]
    have hpow : P.s' ^ (1 - P.β) < 1 := Real.rpow_lt_one hpos.le hlt hexp
    have hpow_pos : 0 < P.s' ^ (1 - P.β) := Real.rpow_pos_of_pos hpos _
    have hinv : P.s' ^ (P.β - 1) = (P.s' ^ (1 - P.β))⁻¹ := by
      rw [← Real.rpow_neg hpos.le]; congr 1; ring
    rw [hinv]
    exact (one_lt_inv₀ hpow_pos).mpr hpow
  linarith

/-- For every `p ≥ p₀`, `α * p^c ≤ ((1 - s) / 2) * p`, so `s * p + α * p^c ≤ s' * p`. -/
theorem shrink_of_ge (P : SepParams) {p : ℝ} (hp : (P.p₀ : ℝ) ≤ p) :
    P.α * p ^ P.c ≤ ((1 - P.s) / 2) * p := by
  have hp0_pos : (0 : ℝ) < P.p₀ := by exact_mod_cast P.hp₀
  have hp_pos : 0 < p := hp0_pos.trans_le hp
  have hcm1 : P.c - 1 ≤ 0 := by linarith [P.hc1]
  have hrpow : p ^ (P.c - 1) ≤ (P.p₀ : ℝ) ^ (P.c - 1) :=
    Real.rpow_le_rpow_of_nonpos hp0_pos hp hcm1
  have hbase : P.α * (P.p₀ : ℝ) ^ (P.c - 1) ≤ (1 - P.s) / 2 := by
    have hmul : P.α * (P.p₀ : ℝ) ^ (P.c - 1) * (P.p₀ : ℝ) = P.α * (P.p₀ : ℝ) ^ P.c := by
      rw [mul_assoc, ← Real.rpow_add_one hp0_pos.ne']
      congr 2; ring
    nlinarith [P.hshrink]
  have hstep : P.α * p ^ (P.c - 1) ≤ (1 - P.s) / 2 :=
    (mul_le_mul_of_nonneg_left hrpow P.hα.le).trans hbase
  have hmul' : P.α * p ^ (P.c - 1) * p = P.α * p ^ P.c := by
    rw [mul_assoc, ← Real.rpow_add_one hp_pos.ne']
    congr 2; ring
  nlinarith

theorem s_add_sep_le_s' (P : SepParams) {p : ℝ} (hp : (P.p₀ : ℝ) ≤ p) :
    P.s * p + P.α * p ^ P.c ≤ P.s' * p := by
  have h := P.shrink_of_ge hp
  unfold s'
  linarith

/-- Default shrinking base threshold for any `(α, s, c)` with `0 < α`, `0 < s < 1`, `0 < c < 1`. -/
noncomputable def make (α s c : ℝ) (hα : 0 < α) (hs0 : 0 < s) (hs1 : s < 1)
    (hc0 : 0 < c) (hc1 : c < 1) : SepParams :=
  let p₀ := max 1 (Nat.ceil ((2 * α / (1 - s)) ^ ((1 - c)⁻¹)))
  { α, s, c, p₀, hα, hs0, hs1, hc0, hc1
    hp₀ := le_max_left _ _
    hshrink := by
      have h1ms : 0 < 1 - s := by linarith
      have h1mc : 0 < 1 - c := by linarith
      have hbase_pos : 0 < 2 * α / (1 - s) := div_pos (by linarith) h1ms
      have hp0_ge : (2 * α / (1 - s)) ^ ((1 - c)⁻¹) ≤ (p₀ : ℝ) := by
        calc
          (2 * α / (1 - s)) ^ ((1 - c)⁻¹)
              ≤ (Nat.ceil ((2 * α / (1 - s)) ^ ((1 - c)⁻¹)) : ℝ) := Nat.le_ceil _
          _ ≤ (p₀ : ℝ) := by exact_mod_cast le_max_right 1 _
      have hp0_pos : (0 : ℝ) < p₀ := by
        have : 1 ≤ p₀ := le_max_left _ _
        exact_mod_cast this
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

/-- Doubling parameters for `2G`: `α' = 2^{1 - c} α`, same `s, c`, and `p₀' = 2 p₀`
(`main.tex:493`). -/
noncomputable def double (P : SepParams) : SepParams where
  α := (2 : ℝ) ^ (1 - P.c) * P.α
  s := P.s
  c := P.c
  p₀ := 2 * P.p₀
  hα := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) P.hα
  hs0 := P.hs0
  hs1 := P.hs1
  hc0 := P.hc0
  hc1 := P.hc1
  hp₀ := by have := P.hp₀; omega
  hshrink := by
    have hp0_pos : (0 : ℝ) < P.p₀ := by exact_mod_cast P.hp₀
    push_cast
    rw [Real.mul_rpow (by norm_num) hp0_pos.le]
    have h2 : (2 : ℝ) ^ (1 - P.c) * (2 : ℝ) ^ P.c = 2 := by
      rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
    have hlhs : (2 : ℝ) ^ (1 - P.c) * P.α * ((2 : ℝ) ^ P.c * (P.p₀ : ℝ) ^ P.c) =
        2 * (P.α * (P.p₀ : ℝ) ^ P.c) := by
      calc
        (2 : ℝ) ^ (1 - P.c) * P.α * ((2 : ℝ) ^ P.c * (P.p₀ : ℝ) ^ P.c)
            = ((2 : ℝ) ^ (1 - P.c) * (2 : ℝ) ^ P.c) * (P.α * (P.p₀ : ℝ) ^ P.c) := by ring
        _ = 2 * (P.α * (P.p₀ : ℝ) ^ P.c) := by rw [h2]
    rw [hlhs]
    linarith [P.hshrink]

@[simp] theorem double_α (P : SepParams) : P.double.α = (2 : ℝ) ^ (1 - P.c) * P.α := by rfl
@[simp] theorem double_s (P : SepParams) : P.double.s = P.s := by rfl
@[simp] theorem double_c (P : SepParams) : P.double.c = P.c := by rfl
@[simp] theorem double_p₀ (P : SepParams) : P.double.p₀ = 2 * P.p₀ := by rfl

end SepParams

/-! ### Separator Hierarchy Predicate -/

section HierarchyPredicate

variable {V : Type} [DecidableEq V]

/-- Predicate asserting that `T` is a valid separator hierarchy for the induced subgraph `G[U]`
with parameters `P` (`main.tex:388-412`). -/
inductive IsSepHierarchyOn (G : SimpleGraph V) (P : SepParams) :
    Finset V → SepTree V → Prop where
  | leaf {U : Finset V} {vs : List V}
      (hnodup : vs.Nodup)
      (hset : vs.toFinset = U)
      (hsmall : vs.length ≤ P.p₀) :
      IsSepHierarchyOn G P U (.leaf vs)
  | node {U : Finset V} {vs l r s : List V} {tl tr : SepTree V}
      (hnodup : vs.Nodup)
      (hset : vs.toFinset = U)
      (hl_nd : l.Nodup) (hr_nd : r.Nodup) (hs_nd : s.Nodup)
      (hlr : Disjoint l.toFinset r.toFinset)
      (hls : Disjoint l.toFinset s.toFinset)
      (hrs : Disjoint r.toFinset s.toFinset)
      (hunion : l.toFinset ∪ r.toFinset ∪ s.toFinset = U)
      (hsep_edge : ∀ u ∈ l, ∀ v ∈ r, ¬ G.Adj u v)
      (hbig : P.p₀ < vs.length)
      (hl_le : (l.length : ℝ) ≤ P.s * (vs.length : ℝ))
      (hr_le : (r.length : ℝ) ≤ P.s * (vs.length : ℝ))
      (hs_le : (s.length : ℝ) ≤ P.α * (vs.length : ℝ) ^ P.c)
      (htl : IsSepHierarchyOn G P (l.toFinset ∪ s.toFinset) tl)
      (htr : IsSepHierarchyOn G P (r.toFinset ∪ s.toFinset) tr) :
      IsSepHierarchyOn G P U (.node vs l r s tl tr)

/-- Predicate asserting that `T` is a valid separator hierarchy for the entire finite graph `G`. -/
def IsSepHierarchy [Fintype V] (G : SimpleGraph V) (P : SepParams) (T : SepTree V) : Prop :=
  IsSepHierarchyOn G P Finset.univ T

theorem isSepHierarchy_iff [Fintype V] {G : SimpleGraph V} {P : SepParams} {T : SepTree V} :
    IsSepHierarchy G P T ↔ IsSepHierarchyOn G P Finset.univ T := by
  rfl

theorem IsSepHierarchyOn.verts_nodup {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) : T.verts.Nodup := by
  cases h with
  | leaf hnd _ _ => exact hnd
  | node hnd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hnd

theorem IsSepHierarchyOn.verts_toFinset {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) : T.verts.toFinset = U := by
  cases h with
  | leaf _ hs _ => exact hs
  | node _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hs

theorem IsSepHierarchyOn.size_eq_card {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) : T.size = U.card := by
  rw [SepTree.size, ← List.toFinset_card_of_nodup h.verts_nodup, h.verts_toFinset]

/-- Every internal root split induces an `IsSeparator` on `G` when `U = univ`. -/
theorem IsSepHierarchy.root_isSeparator [Fintype V] {G : SimpleGraph V} {P : SepParams}
    {vs l r s : List V} {tl tr : SepTree V}
    (h : IsSepHierarchy G P (.node vs l r s tl tr)) :
    IsSeparator G P.s s.toFinset := by
  rw [isSeparator_iff]
  cases h with
  | node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep _ hl_le hr_le _ _ _ =>
    have hcard : vs.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_univ]
    refine ⟨l.toFinset, r.toFinset, hlr, hls, hrs, hunion, fun u hu v hv ↦ ?_, ?_, ?_⟩
    · exact hsep u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
    · rw [List.toFinset_card_of_nodup hl_nd, ← hcard]; exact hl_le
    · rw [List.toFinset_card_of_nodup hr_nd, ← hcard]; exact hr_le

/-- Every edge of `G` with both endpoints in `U` lies inside at least one leaf of `T`. -/
theorem sepTree_adj_in_some_leaf {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (hadj : G.Adj u v) :
    ∃ (vs : List V), (∀ x ∈ vs, x ∈ U) ∧ u ∈ vs ∧ v ∈ vs ∧ vs.length ≤ P.p₀ := by
  induction h with
  | @leaf U vs hnd hset hsmall =>
    refine ⟨vs, fun x hx ↦ hset ▸ List.mem_toFinset.mpr hx,
      List.mem_toFinset.mp (hset.symm ▸ hu), List.mem_toFinset.mp (hset.symm ▸ hv), hsmall⟩
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep _ _ _ _ htl htr
      ihl ihr =>
    have hu' : u ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := hunion.symm ▸ hu
    have hv' : v ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := hunion.symm ▸ hv
    have hsubL : ∀ x ∈ l.toFinset ∪ s.toFinset, x ∈ U := fun x hx ↦ by
      rw [← hunion]; simp only [mem_union] at hx ⊢; tauto
    have hsubR : ∀ x ∈ r.toFinset ∪ s.toFinset, x ∈ U := fun x hx ↦ by
      rw [← hunion]; simp only [mem_union] at hx ⊢; tauto
    simp only [mem_union] at hu' hv'
    rcases hu' with (huL | huR) | huS
    · have hvLS : v ∈ l.toFinset ∪ s.toFinset := by
        rcases hv' with (hvL | hvR) | hvS
        · exact mem_union_left _ hvL
        · exact absurd hadj (hsep u (List.mem_toFinset.mp huL) v (List.mem_toFinset.mp hvR))
        · exact mem_union_right _ hvS
      obtain ⟨vs', hsub, h1, h2, hlen⟩ := ihl (mem_union_left _ huL) hvLS
      exact ⟨vs', fun x hx ↦ hsubL x (hsub x hx), h1, h2, hlen⟩
    · have hvRS : v ∈ r.toFinset ∪ s.toFinset := by
        rcases hv' with (hvL | hvR) | hvS
        · exact absurd hadj.symm (hsep v (List.mem_toFinset.mp hvL) u (List.mem_toFinset.mp huR))
        · exact mem_union_left _ hvR
        · exact mem_union_right _ hvS
      obtain ⟨vs', hsub, h1, h2, hlen⟩ := ihr (mem_union_left _ huR) hvRS
      exact ⟨vs', fun x hx ↦ hsubR x (hsub x hx), h1, h2, hlen⟩
    · rcases hv' with (hvL | hvR) | hvS
      · obtain ⟨vs', hsub, h1, h2, hlen⟩ := ihl (mem_union_right _ huS) (mem_union_left _ hvL)
        exact ⟨vs', fun x hx ↦ hsubL x (hsub x hx), h1, h2, hlen⟩
      · obtain ⟨vs', hsub, h1, h2, hlen⟩ := ihr (mem_union_right _ huS) (mem_union_left _ hvR)
        exact ⟨vs', fun x hx ↦ hsubR x (hsub x hx), h1, h2, hlen⟩
      · obtain ⟨vs', hsub, h1, h2, hlen⟩ := ihl (mem_union_right _ huS) (mem_union_right _ hvS)
        exact ⟨vs', fun x hx ↦ hsubL x (hsub x hx), h1, h2, hlen⟩

/-! ### Child Size & Concavity Potential Inequalities -/

/-- Exact child size relations at an internal node of a valid separator hierarchy. -/
theorem node_children_bounds {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {vs l r s : List V} {tl tr : SepTree V}
    (h : IsSepHierarchyOn G P U (.node vs l r s tl tr)) :
    tl.size + tr.size = vs.length + s.length ∧
    (tl.size : ℝ) ≤ P.s' * (vs.length : ℝ) ∧
    (tr.size : ℝ) ≤ P.s' * (vs.length : ℝ) ∧
    (1 - P.s) * (vs.length : ℝ) ≤ (tl.size : ℝ) ∧
    (1 - P.s) * (vs.length : ℝ) ≤ (tr.size : ℝ) ∧
    (vs.length : ℝ) ≤ (tl.size : ℝ) + (tr.size : ℝ) ∧
    (tl.size : ℝ) + (tr.size : ℝ) ≤ (vs.length : ℝ) + P.α * (vs.length : ℝ) ^ P.c := by
  cases h with
  | node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion _ hbig hl_le hr_le hs_le htl htr =>
    have hv_card : U.card = vs.length := by
      rw [← hset, List.toFinset_card_of_nodup hnd]
    have htl_sz : tl.size = l.length + s.length := by
      rw [htl.size_eq_card, Finset.card_union_of_disjoint hls,
        List.toFinset_card_of_nodup hl_nd, List.toFinset_card_of_nodup hs_nd]
    have htr_sz : tr.size = r.length + s.length := by
      rw [htr.size_eq_card, Finset.card_union_of_disjoint hrs,
        List.toFinset_card_of_nodup hr_nd, List.toFinset_card_of_nodup hs_nd]
    have htot : l.length + r.length + s.length = vs.length := by
      have hdisj_lr_s : Disjoint (l.toFinset ∪ r.toFinset) s.toFinset :=
        Finset.disjoint_union_left.mpr ⟨hls, hrs⟩
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj_lr_s, Finset.card_union_of_disjoint hlr,
        List.toFinset_card_of_nodup hl_nd, List.toFinset_card_of_nodup hr_nd,
        List.toFinset_card_of_nodup hs_nd, hv_card] at hc
      exact hc
    have hsum : tl.size + tr.size = vs.length + s.length := by omega
    have hp_ge : (P.p₀ : ℝ) ≤ (vs.length : ℝ) := by exact_mod_cast hbig.le
    have hsh := P.s_add_sep_le_s' hp_ge
    refine ⟨hsum, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : (tl.size : ℝ) = (l.length : ℝ) + (s.length : ℝ) := by exact_mod_cast htl_sz
      linarith
    · have : (tr.size : ℝ) = (r.length : ℝ) + (s.length : ℝ) := by exact_mod_cast htr_sz
      linarith
    · have : (tl.size : ℝ) = (vs.length : ℝ) - (r.length : ℝ) := by
        have h1 : tl.size + r.length = vs.length := by omega
        have h2 : (tl.size : ℝ) + (r.length : ℝ) = (vs.length : ℝ) := by exact_mod_cast h1
        linarith
      linarith
    · have : (tr.size : ℝ) = (vs.length : ℝ) - (l.length : ℝ) := by
        have h1 : tr.size + l.length = vs.length := by omega
        have h2 : (tr.size : ℝ) + (l.length : ℝ) = (vs.length : ℝ) := by exact_mod_cast h1
        linarith
      linarith
    · have : (tl.size : ℝ) + (tr.size : ℝ) = (vs.length : ℝ) + (s.length : ℝ) := by
        exact_mod_cast hsum
      have hs0 : (0 : ℝ) ≤ s.length := Nat.cast_nonneg _
      linarith
    · have : (tl.size : ℝ) + (tr.size : ℝ) = (vs.length : ℝ) + (s.length : ℝ) := by
        exact_mod_cast hsum
      linarith

/-- Key concavity inequality: if `0 < pL, pR ≤ s' * p` and `p ≤ pL + pR`, then
`pL^β + pR^β ≥ (1 + γ) * p^β`. -/
theorem rpow_split_ge (P : SepParams) {p pL pR : ℝ} (hp : 0 < p) (hpL : 0 < pL) (hpR : 0 < pR)
    (hL_le : pL ≤ P.s' * p) (hR_le : pR ≤ P.s' * p) (hsum : p ≤ pL + pR) :
    (1 + P.γ) * p ^ P.β ≤ pL ^ P.β + pR ^ P.β := by
  have hbm1 : P.β - 1 ≤ 0 := by linarith [P.β_lt_one]
  have hs'p_pos : 0 < P.s' * p := mul_pos P.s'_pos hp
  have h1 : (P.s' * p) ^ (P.β - 1) ≤ pL ^ (P.β - 1) :=
    Real.rpow_le_rpow_of_nonpos hpL hL_le hbm1
  have h2 : (P.s' * p) ^ (P.β - 1) ≤ pR ^ (P.β - 1) :=
    Real.rpow_le_rpow_of_nonpos hpR hR_le hbm1
  have hL' : pL * (P.s' * p) ^ (P.β - 1) ≤ pL ^ P.β := by
    have := mul_le_mul_of_nonneg_left h1 hpL.le
    rwa [← Real.rpow_one_add' hpL.le (by linarith [P.β_pos]), add_sub_cancel] at this
  have hR' : pR * (P.s' * p) ^ (P.β - 1) ≤ pR ^ P.β := by
    have := mul_le_mul_of_nonneg_left h2 hpR.le
    rwa [← Real.rpow_one_add' hpR.le (by linarith [P.β_pos]), add_sub_cancel] at this
  have hadd : (pL + pR) * (P.s' * p) ^ (P.β - 1) ≤ pL ^ P.β + pR ^ P.β := by linarith
  have hsp_ge : p * (P.s' * p) ^ (P.β - 1) ≤ (pL + pR) * (P.s' * p) ^ (P.β - 1) :=
    mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs'p_pos.le _)
  have heq : p * (P.s' * p) ^ (P.β - 1) = (1 + P.γ) * p ^ P.β := by
    rw [Real.mul_rpow P.s'_pos.le hp.le]
    have hmul : p * (P.s' ^ (P.β - 1) * p ^ (P.β - 1)) =
        P.s' ^ (P.β - 1) * (p * p ^ (P.β - 1)) := by ring
    rw [hmul, ← Real.rpow_one_add' hp.le (by linarith [P.β_pos]), add_sub_cancel]
    unfold SepParams.γ
    ring
  linarith

/-! ### Bounded-Size Subtree Depth & Cost Bound -/

/-- At depth `d` below root size `M`, every node has size `≤ (s')^d * M`, bounding `T.height`. -/
private theorem height_le_of_size_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {M : ℝ} (hM : (T.size : ℝ) ≤ M)
    {H : ℕ} (hH : P.s' ^ H * M < 1) : T.height ≤ H := by
  induction h generalizing M H with
  | leaf _ _ _ => exact Nat.zero_le _
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    obtain ⟨_, hL_le, hR_le, _, _, _, _⟩ := node_children_bounds hfull
    have hsz_ge1 : (1 : ℝ) ≤ (vs.length : ℝ) := by
      have := P.hp₀; exact_mod_cast (by omega : 1 ≤ vs.length)
    have hM_ge1 : (1 : ℝ) ≤ M := hsz_ge1.trans hM
    cases H with
    | zero =>
      simp only [pow_zero, one_mul] at hH
      linarith
    | succ H' =>
      have hH' : P.s' ^ H' * (P.s' * M) < 1 := by
        have : P.s' ^ H' * (P.s' * M) = P.s' ^ (H' + 1) * M := by ring
        linarith
      have hL_M : (tl.size : ℝ) ≤ P.s' * M :=
        hL_le.trans (mul_le_mul_of_nonneg_left hM P.s'_pos.le)
      have hR_M : (tr.size : ℝ) ≤ P.s' * M :=
        hR_le.trans (mul_le_mul_of_nonneg_left hM P.s'_pos.le)
      have h1 := ihl hL_M hH'
      have h2 := ihr hR_M hH'
      simp only [SepTree.height]
      omega

/-- Any valid separator tree of size `≤ M` has weighted cost bounded by a function of `M` alone. -/
private theorem weightedCost_le_of_height {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {leafW nodeW constW : ℝ}
    (hlw : 0 ≤ leafW) (hnw : 0 ≤ nodeW) (hcw : 0 ≤ constW)
    {M : ℝ} (hM1 : 1 ≤ M) (hsz : (T.size : ℝ) ≤ M) :
    T.weightedCost leafW nodeW constW P.c ≤
      ((3 : ℝ) ^ T.height) * ((leafW + nodeW + constW) * M) := by
  induction h with
  | @leaf U vs _ _ _ =>
    simp only [SepTree.weightedCost, SepTree.height, pow_zero, one_mul]
    have h1 : leafW * (vs.length : ℝ) ≤ leafW * M := mul_le_mul_of_nonneg_left hsz hlw
    have h2 : 0 ≤ (nodeW + constW) * M := by positivity
    nlinarith
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    simp only [SepTree.size, SepTree.verts] at hsz
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    obtain ⟨_, hL_le, hR_le, _, _, _, _⟩ := node_children_bounds hfull
    have hL_M : (tl.size : ℝ) ≤ M :=
      hL_le.trans (by nlinarith [P.s'_lt_one, P.s'_pos])
    have hR_M : (tr.size : ℝ) ≤ M :=
      hR_le.trans (by nlinarith [P.s'_lt_one, P.s'_pos])
    have h1 := ihl hL_M
    have h2 := ihr hR_M
    have hpowL : (3 : ℝ) ^ tl.height ≤ (3 : ℝ) ^ (max tl.height tr.height) :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hpowR : (3 : ℝ) ^ tr.height ≤ (3 : ℝ) ^ (max tl.height tr.height) :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    have hbase_nn : 0 ≤ (leafW + nodeW + constW) * M := by positivity
    have hpc : (vs.length : ℝ) ^ P.c ≤ M := by
      have hv_ge1 : (1 : ℝ) ≤ (vs.length : ℝ) := by
        have := P.hp₀; exact_mod_cast (by omega : 1 ≤ vs.length)
      have h1' : (vs.length : ℝ) ^ P.c ≤ (vs.length : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hv_ge1 P.hc1.le
      rw [Real.rpow_one] at h1'
      exact h1'.trans hsz
    have hself : nodeW * (vs.length : ℝ) ^ P.c + constW ≤ (leafW + nodeW + constW) * M := by
      have hnw_le : nodeW * (vs.length : ℝ) ^ P.c ≤ nodeW * M :=
        mul_le_mul_of_nonneg_left hpc hnw
      nlinarith
    simp only [SepTree.weightedCost, SepTree.height]
    rw [pow_add, pow_one]
    have hpow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ max tl.height tr.height :=
      one_le_pow₀ (by norm_num)
    have h1' : tl.weightedCost leafW nodeW constW P.c ≤
        (3 : ℝ) ^ max tl.height tr.height * ((leafW + nodeW + constW) * M) :=
      h1.trans (mul_le_mul_of_nonneg_right hpowL hbase_nn)
    have h2' : tr.weightedCost leafW nodeW constW P.c ≤
        (3 : ℝ) ^ max tl.height tr.height * ((leafW + nodeW + constW) * M) :=
      h2.trans (mul_le_mul_of_nonneg_right hpowR hbase_nn)
    nlinarith [hself, h1', h2', hpow_ge1, hbase_nn]

/-! ### Explicit Linear, Cut, and Matching-Recurrence Constants -/

/-- Threshold `P₁(P)` above which the concavity potential `C p - D p^β` stays `≥ (C / 2) p` on
all children of size `≥ (1 - s) P₁`. -/
noncomputable def SepParams.linThresh (P : SepParams) : ℝ :=
  max 1 ((4 * P.α / P.γ) ^ ((1 - P.β)⁻¹)) / (1 - P.s)

private theorem SepParams.one_le_mul_linThresh (P : SepParams) :
    1 ≤ (1 - P.s) * P.linThresh := by
  have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
  unfold SepParams.linThresh
  rw [mul_div_cancel₀ _ h1ms.ne']
  exact le_max_left _ _

private theorem SepParams.one_le_linThresh (P : SepParams) : 1 ≤ P.linThresh := by
  have h1 := P.one_le_mul_linThresh
  have h1ms : 1 - P.s ≤ 1 := by linarith [P.hs0]
  have hlt_pos : 0 < P.linThresh := by
    have h1ms_pos : 0 < 1 - P.s := by linarith [P.hs1]
    nlinarith
  nlinarith

private theorem SepParams.alpha_div_gamma_mul_linThresh_le (P : SepParams) :
    P.α / P.γ * ((1 - P.s) * P.linThresh) ^ (P.β - 1) ≤ 1 / 4 := by
  have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
  have h1mb : 0 < 1 - P.β := by linarith [P.β_lt_one]
  have hbase_pos : 0 < 4 * P.α / P.γ := div_pos (by linarith [P.hα]) P.γ_pos
  have hge : (4 * P.α / P.γ) ^ ((1 - P.β)⁻¹) ≤ (1 - P.s) * P.linThresh := by
    unfold SepParams.linThresh
    rw [mul_div_cancel₀ _ h1ms.ne']
    exact le_max_right _ _
  have hq_pos : 0 < (1 - P.s) * P.linThresh :=
    lt_of_lt_of_le zero_lt_one P.one_le_mul_linThresh
  have hpow : 4 * P.α / P.γ ≤ ((1 - P.s) * P.linThresh) ^ (1 - P.β) := by
    have h1 : ((4 * P.α / P.γ) ^ ((1 - P.β)⁻¹)) ^ (1 - P.β) ≤
        ((1 - P.s) * P.linThresh) ^ (1 - P.β) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hge h1mb.le
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1mb.ne', Real.rpow_one] at h1
    exact h1
  have hpow_pos : 0 < ((1 - P.s) * P.linThresh) ^ (1 - P.β) := Real.rpow_pos_of_pos hq_pos _
  have hneg : ((1 - P.s) * P.linThresh) ^ (P.β - 1) =
      (((1 - P.s) * P.linThresh) ^ (1 - P.β))⁻¹ := by
    rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
  rw [hneg]
  have hdiv : 4 * (P.α / P.γ) * (((1 - P.s) * P.linThresh) ^ (1 - P.β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hpow_pos]
    have h4 : 4 * (P.α / P.γ) = 4 * P.α / P.γ := by ring
    linarith
  linarith

private theorem SepParams.exists_height_linThresh (P : SepParams) :
    ∃ H : ℕ, P.s' ^ H * P.linThresh < 1 := by
  have hlt_pos : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
  obtain ⟨H, hH⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hlt_pos) P.s'_lt_one
  refine ⟨H, ?_⟩
  exact (lt_div_iff₀ hlt_pos).mp hH

/-- Height bound for subtrees of size `≤ P.linThresh`. -/
noncomputable def SepParams.linHeight (P : SepParams) : ℕ :=
  Classical.choose P.exists_height_linThresh

private theorem SepParams.linHeight_spec (P : SepParams) :
    P.s' ^ P.linHeight * P.linThresh < 1 :=
  Classical.choose_spec P.exists_height_linThresh

/-- Constant bounding `weightedCost` on small subtrees of size `≤ P.linThresh`. -/
noncomputable def SepParams.linBase (P : SepParams) (leafW nodeW constW : ℝ) : ℝ :=
  (3 : ℝ) ^ P.linHeight * ((leafW + nodeW + constW) * P.linThresh) + leafW

/-- Linear constant `C(P, leafW, nodeW, constW)` for the concavity-potential bound. -/
noncomputable def SepParams.linConst (P : SepParams) (leafW nodeW constW : ℝ) : ℝ :=
  2 * P.linBase leafW nodeW constW + 4 * (nodeW + constW) / P.γ

/-- Concavity coefficient `D(P, leafW, nodeW, constW)` paired with `linConst`. -/
noncomputable def SepParams.linConcave (P : SepParams) (leafW nodeW constW : ℝ) : ℝ :=
  (P.linConst leafW nodeW constW * P.α + nodeW + constW) / P.γ

theorem SepParams.linConst_nonneg (P : SepParams) {leafW nodeW constW : ℝ}
    (hlw : 0 ≤ leafW) (hnw : 0 ≤ nodeW) (hcw : 0 ≤ constW) :
    0 ≤ P.linConst leafW nodeW constW := by
  unfold SepParams.linConst SepParams.linBase
  have h1 : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
  have h2 : 0 < P.γ := P.γ_pos
  positivity

private theorem SepParams.linPotential_ge_base (P : SepParams) {leafW nodeW constW q : ℝ}
    (hlw : 0 ≤ leafW) (hnw : 0 ≤ nodeW) (hcw : 0 ≤ constW)
    (hq : (1 - P.s) * P.linThresh ≤ q) :
    P.linBase leafW nodeW constW * q ≤
      P.linConst leafW nodeW constW * q - P.linConcave leafW nodeW constW * q ^ P.β := by
  have hq1 : 1 ≤ q := P.one_le_mul_linThresh.trans hq
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hbm1 : P.β - 1 ≤ 0 := by linarith [P.β_lt_one]
  have hq_bm1_le1 : q ^ (P.β - 1) ≤ 1 := by
    have := Real.rpow_le_rpow_of_nonpos zero_lt_one hq1 hbm1
    simpa using this
  have hq_bm1_leT : q ^ (P.β - 1) ≤ ((1 - P.s) * P.linThresh) ^ (P.β - 1) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one P.one_le_mul_linThresh) hq hbm1
  have hC_nn : 0 ≤ P.linConst leafW nodeW constW := P.linConst_nonneg hlw hnw hcw
  have hD_le : P.linConcave leafW nodeW constW * q ^ (P.β - 1) ≤
      P.linConst leafW nodeW constW / 2 := by
    have hsplit : P.linConcave leafW nodeW constW * q ^ (P.β - 1) =
        P.linConst leafW nodeW constW * (P.α / P.γ * q ^ (P.β - 1)) +
        ((nodeW + constW) / P.γ) * q ^ (P.β - 1) := by
      unfold SepParams.linConcave; ring
    rw [hsplit]
    have h1 : P.α / P.γ * q ^ (P.β - 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hq_bm1_leT (div_nonneg P.hα.le P.γ_pos.le)).trans
        P.alpha_div_gamma_mul_linThresh_le
    have h2 : P.linConst leafW nodeW constW * (P.α / P.γ * q ^ (P.β - 1)) ≤
        P.linConst leafW nodeW constW / 4 := by
      have := mul_le_mul_of_nonneg_left h1 hC_nn
      linarith
    have h3 : ((nodeW + constW) / P.γ) * q ^ (P.β - 1) ≤ (nodeW + constW) / P.γ := by
      have hnn : 0 ≤ (nodeW + constW) / P.γ := div_nonneg (by linarith) P.γ_pos.le
      nlinarith
    have h4 : (nodeW + constW) / P.γ ≤ P.linConst leafW nodeW constW / 4 := by
      unfold SepParams.linConst SepParams.linBase
      have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
      have hB : 0 ≤ (3 : ℝ) ^ P.linHeight * ((leafW + nodeW + constW) * P.linThresh) + leafW := by
        positivity
      have hrew : 4 * (nodeW + constW) / P.γ = 4 * ((nodeW + constW) / P.γ) := by ring
      linarith
    linarith
  have hqb : q ^ P.β = q * q ^ (P.β - 1) := by
    rw [← Real.rpow_one_add' hq_pos.le (by linarith [P.β_pos]), add_sub_cancel]
  have hB_le : P.linBase leafW nodeW constW ≤ P.linConst leafW nodeW constW / 2 := by
    unfold SepParams.linConst
    have hnn : 0 ≤ (nodeW + constW) / P.γ := div_nonneg (by linarith) P.γ_pos.le
    have hrew : 4 * (nodeW + constW) / P.γ = 4 * ((nodeW + constW) / P.γ) := by ring
    linarith
  rw [hqb]
  nlinarith

private theorem weightedCost_le_potential {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {leafW nodeW constW : ℝ}
    (hlw : 0 ≤ leafW) (hnw : 0 ≤ nodeW) (hcw : 0 ≤ constW)
    (hge : (1 - P.s) * P.linThresh ≤ (T.size : ℝ)) :
    T.weightedCost leafW nodeW constW P.c ≤
      P.linConst leafW nodeW constW * (T.size : ℝ) -
        P.linConcave leafW nodeW constW * (T.size : ℝ) ^ P.β := by
  induction h with
  | @leaf U vs hnd hset hsmall =>
    have hbase := P.linPotential_ge_base hlw hnw hcw hge
    have hlw_le : leafW ≤ P.linBase leafW nodeW constW := by
      unfold SepParams.linBase
      have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
      have : 0 ≤ (3 : ℝ) ^ P.linHeight * ((leafW + nodeW + constW) * P.linThresh) := by positivity
      linarith
    simp only [SepTree.weightedCost, SepTree.size, SepTree.verts] at hbase ⊢
    have hv_nn : (0 : ℝ) ≤ (vs.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    by_cases hsmall : (vs.length : ℝ) ≤ P.linThresh
    · have hh : (SepTree.node vs l r s tl tr).height ≤ P.linHeight :=
        height_le_of_size_le hfull hsmall P.linHeight_spec
      have hwc := weightedCost_le_of_height hfull hlw hnw hcw P.one_le_linThresh hsmall
      have hpow_le : (3 : ℝ) ^ (SepTree.node vs l r s tl tr).height ≤ (3 : ℝ) ^ P.linHeight :=
        pow_le_pow_right₀ (by norm_num) hh
      have hnn : 0 ≤ (leafW + nodeW + constW) * P.linThresh := by
        have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
        positivity
      have hle_B : (SepTree.node vs l r s tl tr).weightedCost leafW nodeW constW P.c ≤
          P.linBase leafW nodeW constW := by
        unfold SepParams.linBase
        have := mul_le_mul_of_nonneg_right hpow_le hnn
        linarith
      have hq1 : (1 : ℝ) ≤ (vs.length : ℝ) := P.one_le_mul_linThresh.trans hge
      have hB_nn : 0 ≤ P.linBase leafW nodeW constW := by
        unfold SepParams.linBase
        have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
        positivity
      have hbase := P.linPotential_ge_base hlw hnw hcw hge
      simp only [SepTree.size, SepTree.verts] at hbase ⊢
      nlinarith
    · push Not at hsmall
      obtain ⟨_, hL_le, hR_le, hL_ge, hR_ge, hsum_ge, hsum_le⟩ := node_children_bounds hfull
      have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
      have hL_geT : (1 - P.s) * P.linThresh ≤ (tl.size : ℝ) := by nlinarith
      have hR_geT : (1 - P.s) * P.linThresh ≤ (tr.size : ℝ) := by nlinarith
      have hihL := ihl hL_geT
      have hihR := ihr hR_geT
      have hp1 : (1 : ℝ) ≤ (vs.length : ℝ) := P.one_le_linThresh.trans hsmall.le
      have hp_pos : (0 : ℝ) < (vs.length : ℝ) := lt_of_lt_of_le zero_lt_one hp1
      have hpL_pos : (0 : ℝ) < (tl.size : ℝ) :=
        lt_of_lt_of_le zero_lt_one (P.one_le_mul_linThresh.trans hL_geT)
      have hpR_pos : (0 : ℝ) < (tr.size : ℝ) :=
        lt_of_lt_of_le zero_lt_one (P.one_le_mul_linThresh.trans hR_geT)
      have hsplit := rpow_split_ge P hp_pos hpL_pos hpR_pos hL_le hR_le hsum_ge
      have hpc_le_pb : (vs.length : ℝ) ^ P.c ≤ (vs.length : ℝ) ^ P.β :=
        Real.rpow_le_rpow_of_exponent_le hp1 P.β_gt_c.le
      have h1_le_pb : (1 : ℝ) ≤ (vs.length : ℝ) ^ P.β :=
        Real.one_le_rpow hp1 P.β_pos.le
      have hC_nn : 0 ≤ P.linConst leafW nodeW constW := P.linConst_nonneg hlw hnw hcw
      have hD_nn : 0 ≤ P.linConcave leafW nodeW constW := by
        unfold SepParams.linConcave
        exact div_nonneg (by nlinarith [P.hα]) P.γ_pos.le
      have hD_gamma : P.linConcave leafW nodeW constW * P.γ =
          P.linConst leafW nodeW constW * P.α + nodeW + constW := by
        unfold SepParams.linConcave
        exact div_mul_cancel₀ _ P.γ_pos.ne'
      simp only [SepTree.weightedCost]
      change nodeW * (vs.length : ℝ) ^ P.c + constW + tl.weightedCost leafW nodeW constW P.c +
          tr.weightedCost leafW nodeW constW P.c ≤
        P.linConst leafW nodeW constW * (vs.length : ℝ) -
          P.linConcave leafW nodeW constW * (vs.length : ℝ) ^ P.β
      have hC_step : P.linConst leafW nodeW constW * ((tl.size : ℝ) + (tr.size : ℝ)) ≤
          P.linConst leafW nodeW constW * ((vs.length : ℝ) + P.α * (vs.length : ℝ) ^ P.c) :=
        mul_le_mul_of_nonneg_left hsum_le hC_nn
      have hD_step : P.linConcave leafW nodeW constW * ((1 + P.γ) * (vs.length : ℝ) ^ P.β) ≤
          P.linConcave leafW nodeW constW * ((tl.size : ℝ) ^ P.β + (tr.size : ℝ) ^ P.β) :=
        mul_le_mul_of_nonneg_left hsplit hD_nn
      have hC_alpha : P.linConst leafW nodeW constW * P.α * (vs.length : ℝ) ^ P.c ≤
          P.linConst leafW nodeW constW * P.α * (vs.length : ℝ) ^ P.β :=
        mul_le_mul_of_nonneg_left hpc_le_pb (mul_nonneg hC_nn P.hα.le)
      have hnw_step : nodeW * (vs.length : ℝ) ^ P.c ≤ nodeW * (vs.length : ℝ) ^ P.β :=
        mul_le_mul_of_nonneg_left hpc_le_pb hnw
      have hcw_step : constW ≤ constW * (vs.length : ℝ) ^ P.β := by nlinarith
      have hDg : P.linConcave leafW nodeW constW * ((1 + P.γ) * (vs.length : ℝ) ^ P.β) =
          P.linConcave leafW nodeW constW * (vs.length : ℝ) ^ P.β +
            (P.linConst leafW nodeW constW * P.α + nodeW + constW) * (vs.length : ℝ) ^ P.β := by
        calc
          P.linConcave leafW nodeW constW * ((1 + P.γ) * (vs.length : ℝ) ^ P.β)
              = P.linConcave leafW nodeW constW * (vs.length : ℝ) ^ P.β +
                  (P.linConcave leafW nodeW constW * P.γ) * (vs.length : ℝ) ^ P.β := by ring
          _ = P.linConcave leafW nodeW constW * (vs.length : ℝ) ^ P.β +
                (P.linConst leafW nodeW constW * P.α + nodeW + constW) * (vs.length : ℝ) ^ P.β := by
              rw [hD_gamma]
      linarith

/-- Universal linear bound on weighted tree cost for any valid separator hierarchy `T`. -/
theorem sepTree_linear_bound {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {leafW nodeW constW : ℝ}
    (hlw : 0 ≤ leafW) (hnw : 0 ≤ nodeW) (hcw : 0 ≤ constW) :
    T.weightedCost leafW nodeW constW P.c ≤ P.linConst leafW nodeW constW * (T.size : ℝ) := by
  by_cases h0 : T.size = 0
  · cases h with
    | leaf _ _ _ =>
      simp only [SepTree.size, SepTree.verts] at h0
      simp [SepTree.weightedCost, SepTree.size, SepTree.verts, h0]
    | node _ _ _ _ _ _ _ _ _ _ hbig _ _ _ _ _ =>
      simp only [SepTree.size, SepTree.verts] at h0
      have := P.hp₀; omega
  · by_cases hsmall : (T.size : ℝ) ≤ P.linThresh
    · have hh : T.height ≤ P.linHeight := height_le_of_size_le h hsmall P.linHeight_spec
      have hwc := weightedCost_le_of_height h hlw hnw hcw P.one_le_linThresh hsmall
      have hpow_le : (3 : ℝ) ^ T.height ≤ (3 : ℝ) ^ P.linHeight :=
        pow_le_pow_right₀ (by norm_num) hh
      have hnn : 0 ≤ (leafW + nodeW + constW) * P.linThresh := by
        have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
        positivity
      have hle_B : T.weightedCost leafW nodeW constW P.c ≤ P.linBase leafW nodeW constW := by
        unfold SepParams.linBase
        have := mul_le_mul_of_nonneg_right hpow_le hnn
        linarith
      have hsz1 : (1 : ℝ) ≤ (T.size : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have hB_le : P.linBase leafW nodeW constW ≤ P.linConst leafW nodeW constW := by
        unfold SepParams.linConst
        have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
        have hB : 0 ≤ P.linBase leafW nodeW constW := by unfold SepParams.linBase; positivity
        have hγ : 0 < P.γ := P.γ_pos
        have h4 : 0 ≤ 4 * (nodeW + constW) / P.γ := by positivity
        linarith
      have hC_nn : 0 ≤ P.linConst leafW nodeW constW := P.linConst_nonneg hlw hnw hcw
      nlinarith
    · push Not at hsmall
      have hge : (1 - P.s) * P.linThresh ≤ (T.size : ℝ) := by
        have hT : 0 < P.linThresh := lt_of_lt_of_le zero_lt_one P.one_le_linThresh
        nlinarith [P.hs0]
      have hpot := weightedCost_le_potential h hlw hnw hcw hge
      have hD_nn : 0 ≤ P.linConcave leafW nodeW constW := by
        unfold SepParams.linConcave
        exact div_nonneg (by nlinarith [P.linConst_nonneg hlw hnw hcw, P.hα]) P.γ_pos.le
      have hpow_nn : 0 ≤ (T.size : ℝ) ^ P.β := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith

/-- Total leaf vertex sum is `O(n)`. -/
theorem sepTree_leafVertSum_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.leafVertSum : ℝ) ≤ P.linConst 1 0 0 * (T.size : ℝ) := by
  have heq : ∀ T' : SepTree V, (T'.leafVertSum : ℝ) = T'.weightedCost 1 0 0 P.c := by
    intro T'
    induction T' with
    | leaf vs => simp [SepTree.leafVertSum, SepTree.weightedCost]
    | node vs _ _ _ l r ihl ihr =>
      simp only [SepTree.leafVertSum, SepTree.weightedCost, Nat.cast_add, zero_mul, add_zero,
        zero_add, ihl, ihr]
  rw [heq T]
  exact sepTree_linear_bound h (by norm_num) le_rfl le_rfl

/-- Total leaf pair sum `∑_ℓ |V_ℓ|^2` is `O(n)` (with constant `p₀ · linConst 1 0 0`). -/
theorem sepTree_leafPairSum_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.leafPairSum : ℝ) ≤ (P.p₀ : ℝ) * P.linConst 1 0 0 * (T.size : ℝ) := by
  have hle : T.leafPairSum ≤ P.p₀ * T.leafVertSum := by
    induction h with
    | leaf _ _ hsmall =>
      simp only [SepTree.leafPairSum, SepTree.leafVertSum]
      exact Nat.mul_le_mul_right _ hsmall
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr =>
      simp only [SepTree.leafPairSum, SepTree.leafVertSum, Nat.mul_add]
      omega
  have hleR : (T.leafPairSum : ℝ) ≤ (P.p₀ : ℝ) * (T.leafVertSum : ℝ) := by exact_mod_cast hle
  have hlv := sepTree_leafVertSum_le h
  have hp0 : (0 : ℝ) ≤ P.p₀ := Nat.cast_nonneg _
  nlinarith

/-- Total separator sum `∑_w |S_w|` is `O(n)`. -/
theorem sepTree_sepSum_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.sepSum : ℝ) ≤ P.linConst 0 P.α 0 * (T.size : ℝ) := by
  have hle : (T.sepSum : ℝ) ≤ T.weightedCost 0 P.α 0 P.c := by
    induction h with
    | leaf _ _ _ => simp [SepTree.sepSum, SepTree.weightedCost]
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ hs_le _ _ ihl ihr =>
      simp only [SepTree.sepSum, SepTree.weightedCost, Nat.cast_add, add_zero]
      linarith
  exact hle.trans (sepTree_linear_bound h le_rfl P.hα.le le_rfl)

/-- Total node count of `T` is `O(n)` (at most `linConst 1 0 1 * |V| + 1`). -/
theorem sepTree_nodeCount_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.nodeCount : ℝ) ≤ P.linConst 1 0 1 * (T.size : ℝ) + 1 := by
  by_cases h0 : T.size = 0
  · cases h with
    | leaf _ _ _ =>
      have hC : 0 ≤ P.linConst 1 0 1 := P.linConst_nonneg (by norm_num) le_rfl (by norm_num)
      simp only [SepTree.nodeCount, Nat.cast_one, SepTree.size, SepTree.verts] at h0 ⊢
      simp [h0]
    | node _ _ _ _ _ _ _ _ _ _ hbig _ _ _ _ _ =>
      simp only [SepTree.size, SepTree.verts] at h0
      have := P.hp₀; omega
  · have hle : ∀ {U' : Finset V} {T' : SepTree V},
        IsSepHierarchyOn G P U' T' → 0 < T'.size →
        (T'.nodeCount : ℝ) ≤ T'.weightedCost 1 0 1 P.c := by
      intro U' T' h' hpos
      induction h' with
      | leaf _ _ _ =>
        simp only [SepTree.nodeCount, SepTree.weightedCost, one_mul, Nat.cast_one]
        exact_mod_cast hpos
      | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
          hs_le htl htr ihl ihr =>
        have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
          hl_le hr_le hs_le htl htr
        obtain ⟨_, _, _, hL_ge, hR_ge, _, _⟩ := node_children_bounds hfull
        have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
        have hv_pos : (0 : ℝ) < (vs.length : ℝ) := by exact_mod_cast hpos
        have hL_pos : 0 < tl.size := by
          have : (0 : ℝ) < (tl.size : ℝ) := lt_of_lt_of_le (mul_pos h1ms hv_pos) hL_ge
          exact_mod_cast this
        have hR_pos : 0 < tr.size := by
          have : (0 : ℝ) < (tr.size : ℝ) := lt_of_lt_of_le (mul_pos h1ms hv_pos) hR_ge
          exact_mod_cast this
        have h1 := ihl hL_pos
        have h2 := ihr hR_pos
        simp only [SepTree.nodeCount, SepTree.weightedCost, Nat.cast_add, Nat.cast_one,
          zero_mul, zero_add]
        linarith
    have h1 := hle h (Nat.pos_of_ne_zero h0)
    have h2 := sepTree_linear_bound h (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
    linarith

/-! ### Top-Down Threshold-`r` Cut & Region Bound -/

/-- Concavity coefficient `D₀ = 2 α / γ` for the top-down `r`-cut potential. -/
noncomputable def SepParams.cutD0 (P : SepParams) : ℝ :=
  2 * P.α / P.γ

/-- Leading coefficient `C₀` for the top-down `r`-cut potential. -/
noncomputable def SepParams.cutC0 (P : SepParams) : ℝ :=
  2 * P.cutD0 * (1 - P.s) ^ (P.β - 1) + 2 / (1 - P.s)

/-- Scale threshold `R₁(P)` above which `cutC0 * r^{c - 1} ≤ 1`. -/
noncomputable def SepParams.cutR1 (P : SepParams) : ℝ :=
  max 1 (P.cutC0 ^ ((1 - P.c)⁻¹))

/-- Universal constant `cutConst(P)` in `truncLeafCount r + truncSepSum r ≤ 1 + C n / r^{1-c}`. -/
noncomputable def SepParams.cutConst (P : SepParams) : ℝ :=
  max P.cutC0 ((P.linConst 1 0 1 + P.linConst 0 P.α 0) * P.cutR1 ^ (1 - P.c))

theorem SepParams.cutD0_pos (P : SepParams) : 0 < P.cutD0 :=
  div_pos (by linarith [P.hα]) P.γ_pos

theorem SepParams.cutC0_pos (P : SepParams) : 0 < P.cutC0 := by
  unfold SepParams.cutC0
  have h1 : 0 < 1 - P.s := by linarith [P.hs1]
  have h2 : 0 < P.cutD0 := P.cutD0_pos
  positivity

theorem SepParams.cutConst_pos (P : SepParams) : 0 < P.cutConst :=
  lt_of_lt_of_le P.cutC0_pos (le_max_left _ _)

private theorem SepParams.cutC0_mul_rpow_le_one (P : SepParams) {r : ℝ} (hr : P.cutR1 ≤ r) :
    P.cutC0 * r ^ (P.c - 1) ≤ 1 := by
  have h1mc : 0 < 1 - P.c := by linarith [P.hc1]
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hr_ge : P.cutC0 ^ ((1 - P.c)⁻¹) ≤ r := (le_max_right _ _).trans hr
  have hpow : P.cutC0 ≤ r ^ (1 - P.c) := by
    have h1 : (P.cutC0 ^ ((1 - P.c)⁻¹)) ^ (1 - P.c) ≤ r ^ (1 - P.c) :=
      Real.rpow_le_rpow (Real.rpow_nonneg P.cutC0_pos.le _) hr_ge h1mc.le
    rw [← Real.rpow_mul P.cutC0_pos.le, inv_mul_cancel₀ h1mc.ne', Real.rpow_one] at h1
    exact h1
  have hneg : r ^ (P.c - 1) = (r ^ (1 - P.c))⁻¹ := by
    rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
  rw [hneg]
  exact (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)).mpr (by linarith)

private theorem SepParams.cutPotential_ge_one (P : SepParams) {r q : ℝ}
    (hr1 : 1 ≤ r) (hq : (1 - P.s) * r ≤ q) :
    1 ≤ P.cutC0 * r ^ (P.c - 1) * q - P.cutD0 * r ^ (P.c - P.β) * q ^ P.β := by
  have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hq_pos : 0 < q := lt_of_lt_of_le (mul_pos h1ms hr_pos) hq
  have hbm1 : P.β - 1 ≤ 0 := by linarith [P.β_lt_one]
  have hratio_ge : 1 - P.s ≤ q / r := (le_div_iff₀ hr_pos).mpr hq
  have hratio_pow : (q / r) ^ (P.β - 1) ≤ (1 - P.s) ^ (P.β - 1) :=
    Real.rpow_le_rpow_of_nonpos h1ms hratio_ge hbm1
  have hrew : r ^ (P.c - P.β) * q ^ P.β = (q / r) ^ (P.β - 1) * (r ^ (P.c - 1) * q) := by
    rw [Real.div_rpow hq_pos.le hr_pos.le]
    have hq_split : q ^ P.β = q ^ (P.β - 1) * q := by
      rw [← Real.rpow_add_one hq_pos.ne']; congr 1; ring
    have hr_split : r ^ (P.c - P.β) = r ^ (P.c - 1) / r ^ (P.β - 1) := by
      rw [← Real.rpow_sub hr_pos]; congr 1; ring
    rw [hq_split, hr_split]
    ring
  have hrq_pos : 0 < r ^ (P.c - 1) * q := mul_pos (Real.rpow_pos_of_pos hr_pos _) hq_pos
  have hterm : P.cutD0 * r ^ (P.c - P.β) * q ^ P.β ≤
      P.cutD0 * (1 - P.s) ^ (P.β - 1) * (r ^ (P.c - 1) * q) := by
    have hmul := mul_le_mul_of_nonneg_right hratio_pow hrq_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul P.cutD0_pos.le
    rw [mul_assoc, hrew]
    linarith
  have hdiff : (1 / (1 - P.s)) * (r ^ (P.c - 1) * q) ≤
      (P.cutC0 - P.cutD0 * (1 - P.s) ^ (P.β - 1)) * (r ^ (P.c - 1) * q) := by
    apply mul_le_mul_of_nonneg_right _ hrq_pos.le
    unfold SepParams.cutC0
    have hpos1 : 0 < P.cutD0 * (1 - P.s) ^ (P.β - 1) :=
      mul_pos P.cutD0_pos (Real.rpow_pos_of_pos h1ms _)
    have hpos2 : 0 < 1 / (1 - P.s) := div_pos zero_lt_one h1ms
    have h2div : 2 / (1 - P.s) = 2 * (1 / (1 - P.s)) := by ring
    linarith
  have hge_rc : r ^ P.c ≤ (1 / (1 - P.s)) * (r ^ (P.c - 1) * q) := by
    have h1 : r ^ (P.c - 1) * ((1 - P.s) * r) ≤ r ^ (P.c - 1) * q :=
      mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hr_pos.le _)
    have h2 : (1 / (1 - P.s)) * (r ^ (P.c - 1) * ((1 - P.s) * r)) = r ^ P.c := by
      have hrr : r ^ (P.c - 1) * r = r ^ P.c := by
        rw [← Real.rpow_add_one hr_pos.ne']; congr 1; ring
      calc
        (1 / (1 - P.s)) * (r ^ (P.c - 1) * ((1 - P.s) * r))
            = ((1 - P.s) / (1 - P.s)) * (r ^ (P.c - 1) * r) := by ring
        _ = 1 * r ^ P.c := by rw [div_self h1ms.ne', hrr]
        _ = r ^ P.c := one_mul _
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one h1ms.le)
    linarith
  have h1_le_rc : 1 ≤ r ^ P.c := Real.one_le_rpow hr1 P.hc0.le
  linarith

private theorem trunc_le_cutPotential {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {r : ℕ}
    (hr : P.cutR1 ≤ (r : ℝ)) (hge : (1 - P.s) * (r : ℝ) ≤ (T.size : ℝ)) :
    (T.truncLeafCount r : ℝ) + (T.truncSepSum r : ℝ) ≤
      P.cutC0 * (r : ℝ) ^ (P.c - 1) * (T.size : ℝ) -
        P.cutD0 * (r : ℝ) ^ (P.c - P.β) * (T.size : ℝ) ^ P.β := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := (le_max_left _ _).trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  induction h with
  | leaf _ _ _ =>
    simp only [SepTree.truncLeafCount, SepTree.truncSepSum, Nat.cast_one, Nat.cast_zero, add_zero]
    exact P.cutPotential_ge_one hr1 hge
  | @node U vs ls rs ss tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    by_cases hle : vs.length ≤ r
    · simp only [SepTree.truncLeafCount, SepTree.truncSepSum, ite_eq_left hle, Nat.cast_one,
        Nat.cast_zero, add_zero]
      exact P.cutPotential_ge_one hr1 hge
    · simp only [SepTree.truncLeafCount, SepTree.truncSepSum, ite_eq_right hle, Nat.cast_add]
      have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
        hl_le hr_le hs_le htl htr
      obtain ⟨_, hL_le, hR_le, hL_ge, hR_ge, hsum_ge, hsum_le⟩ := node_children_bounds hfull
      have h1ms : 0 < 1 - P.s := by linarith [P.hs1]
      have hr_lt_v : (r : ℝ) < (vs.length : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
      have hL_geR : (1 - P.s) * (r : ℝ) ≤ (tl.size : ℝ) := by nlinarith
      have hR_geR : (1 - P.s) * (r : ℝ) ≤ (tr.size : ℝ) := by nlinarith
      have hihL := ihl hL_geR
      have hihR := ihr hR_geR
      have hp_pos : (0 : ℝ) < (vs.length : ℝ) := hr_pos.trans hr_lt_v
      have hpL_pos : (0 : ℝ) < (tl.size : ℝ) := lt_of_lt_of_le (mul_pos h1ms hr_pos) hL_geR
      have hpR_pos : (0 : ℝ) < (tr.size : ℝ) := lt_of_lt_of_le (mul_pos h1ms hr_pos) hR_geR
      have hsplit := rpow_split_ge P hp_pos hpL_pos hpR_pos hL_le hR_le hsum_ge
      have hcm_b : P.c - P.β ≤ 0 := by linarith [P.β_gt_c]
      have hpc_le : (vs.length : ℝ) ^ P.c ≤ (r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β := by
        have h1 : (vs.length : ℝ) ^ (P.c - P.β) ≤ (r : ℝ) ^ (P.c - P.β) :=
          Real.rpow_le_rpow_of_nonpos hr_pos hr_lt_v.le hcm_b
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le P.β)
        rwa [← Real.rpow_add hp_pos, sub_add_cancel] at h2
      have hCr : P.cutC0 * (r : ℝ) ^ (P.c - 1) ≤ 1 := P.cutC0_mul_rpow_le_one hr
      have hCr_nn : 0 ≤ P.cutC0 * (r : ℝ) ^ (P.c - 1) :=
        mul_nonneg P.cutC0_pos.le (Real.rpow_nonneg hr_pos.le _)
      have hD_nn : 0 ≤ P.cutD0 * (r : ℝ) ^ (P.c - P.β) :=
        mul_nonneg P.cutD0_pos.le (Real.rpow_nonneg hr_pos.le _)
      have hD_gamma : P.cutD0 * P.γ = 2 * P.α := by
        unfold SepParams.cutD0
        exact div_mul_cancel₀ _ P.γ_pos.ne'
      have hC_step : P.cutC0 * (r : ℝ) ^ (P.c - 1) * ((tl.size : ℝ) + (tr.size : ℝ)) ≤
          P.cutC0 * (r : ℝ) ^ (P.c - 1) * ((vs.length : ℝ) + P.α * (vs.length : ℝ) ^ P.c) :=
        mul_le_mul_of_nonneg_left hsum_le hCr_nn
      have hC_sep : P.cutC0 * (r : ℝ) ^ (P.c - 1) * (P.α * (vs.length : ℝ) ^ P.c) ≤
          P.α * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β) := by
        have h1 : P.cutC0 * (r : ℝ) ^ (P.c - 1) * (P.α * (vs.length : ℝ) ^ P.c) ≤
            1 * (P.α * (vs.length : ℝ) ^ P.c) :=
          mul_le_mul_of_nonneg_right hCr (mul_nonneg P.hα.le (Real.rpow_nonneg hp_pos.le _))
        have h2 : P.α * (vs.length : ℝ) ^ P.c ≤
            P.α * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β) :=
          mul_le_mul_of_nonneg_left hpc_le P.hα.le
        linarith
      have hD_step : P.cutD0 * (r : ℝ) ^ (P.c - P.β) * ((1 + P.γ) * (vs.length : ℝ) ^ P.β) ≤
          P.cutD0 * (r : ℝ) ^ (P.c - P.β) * ((tl.size : ℝ) ^ P.β + (tr.size : ℝ) ^ P.β) :=
        mul_le_mul_of_nonneg_left hsplit hD_nn
      have hs_bound : (ss.length : ℝ) ≤ P.α * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β) :=
        hs_le.trans (mul_le_mul_of_nonneg_left hpc_le P.hα.le)
      simp only [SepTree.size, SepTree.verts] at hihL hihR hC_step hD_step ⊢
      have hcancel : P.cutD0 * (r : ℝ) ^ (P.c - P.β) * ((1 + P.γ) * (vs.length : ℝ) ^ P.β) =
          P.cutD0 * (r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β +
            2 * (P.α * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β)) := by
        calc
          P.cutD0 * (r : ℝ) ^ (P.c - P.β) * ((1 + P.γ) * (vs.length : ℝ) ^ P.β)
              = P.cutD0 * (r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β +
                  (P.cutD0 * P.γ) * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β) := by ring
          _ = P.cutD0 * (r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β +
                2 * (P.α * ((r : ℝ) ^ (P.c - P.β) * (vs.length : ℝ) ^ P.β)) := by
              rw [hD_gamma]; ring
      linarith

/-- Universal top-down `r`-cut bound: for every `1 ≤ r`, the number of maximal subtrees of size
`≤ r` plus the sum of separator sizes above `r` is at most `1 + cutConst(P) * n / r^{1 - c}`. -/
theorem sepTree_cut_bound {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {r : ℕ} (hr1 : 1 ≤ r) :
    (T.truncLeafCount r : ℝ) + (T.truncSepSum r : ℝ) ≤
      1 + P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ (1 - P.c) := Real.rpow_pos_of_pos hr_pos _
  by_cases hle : T.size ≤ r
  · have htr : T.truncLeafCount r = 1 ∧ T.truncSepSum r = 0 := by
      cases T with
      | leaf _ => simp [SepTree.truncLeafCount, SepTree.truncSepSum]
      | node vs _ _ _ _ _ =>
        simp only [SepTree.size, SepTree.verts] at hle
        simp [SepTree.truncLeafCount, SepTree.truncSepSum, hle]
    rw [htr.1, htr.2]
    have hnn : 0 ≤ P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) :=
      div_nonneg (mul_nonneg P.cutConst_pos.le (Nat.cast_nonneg _)) hr_pow_pos.le
    norm_num
    linarith
  · push Not at hle
    by_cases hbig : P.cutR1 ≤ (r : ℝ)
    · have hge : (1 - P.s) * (r : ℝ) ≤ (T.size : ℝ) := by
        have hltR : (r : ℝ) < (T.size : ℝ) := by exact_mod_cast hle
        nlinarith [P.hs0]
      have hpot := trunc_le_cutPotential h hbig hge
      have hD_nn : 0 ≤ P.cutD0 * (r : ℝ) ^ (P.c - P.β) * (T.size : ℝ) ^ P.β := by
        have h1 := P.cutD0_pos.le
        have h2 := Real.rpow_nonneg hr_pos.le (P.c - P.β)
        have h3 := Real.rpow_nonneg (Nat.cast_nonneg T.size) P.β
        positivity
      have hrew : P.cutC0 * (r : ℝ) ^ (P.c - 1) * (T.size : ℝ) =
          P.cutC0 * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by
        have hneg : (r : ℝ) ^ (P.c - 1) = ((r : ℝ) ^ (1 - P.c))⁻¹ := by
          rw [← Real.rpow_neg hr_pos.le]; congr 1; ring
        rw [hneg]; ring
      have hC_le : P.cutC0 ≤ P.cutConst := le_max_left _ _
      have hmon : P.cutC0 * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) ≤
          P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by
        apply div_le_div_of_nonneg_right _ hr_pow_pos.le
        exact mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      linarith
    · push Not at hbig
      have h1 : (T.truncLeafCount r : ℝ) ≤ (T.nodeCount : ℝ) := by
        exact_mod_cast T.truncLeafCount_le_nodeCount r
      have h2 : (T.truncSepSum r : ℝ) ≤ (T.sepSum : ℝ) := by
        exact_mod_cast T.truncSepSum_le_sepSum r
      have h3 := sepTree_nodeCount_le h
      have h4 := sepTree_sepSum_le h
      have hpow_le : (r : ℝ) ^ (1 - P.c) ≤ P.cutR1 ^ (1 - P.c) :=
        Real.rpow_le_rpow hr_pos.le hbig.le (by linarith [P.hc1])
      have hratio : 1 ≤ P.cutR1 ^ (1 - P.c) / (r : ℝ) ^ (1 - P.c) :=
        (one_le_div hr_pow_pos).mpr hpow_le
      have hL_nn : 0 ≤ P.linConst 1 0 1 + P.linConst 0 P.α 0 := by
        have := P.linConst_nonneg (by norm_num : (0 : ℝ) ≤ 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1)
        have := P.linConst_nonneg le_rfl P.hα.le le_rfl
        linarith
      have hC_ge : (P.linConst 1 0 1 + P.linConst 0 P.α 0) * P.cutR1 ^ (1 - P.c) ≤ P.cutConst :=
        le_max_right _ _
      have hmul : (P.linConst 1 0 1 + P.linConst 0 P.α 0) * (T.size : ℝ) ≤
          P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by
        have hstep1 : (P.linConst 1 0 1 + P.linConst 0 P.α 0) * (T.size : ℝ) ≤
            (P.linConst 1 0 1 + P.linConst 0 P.α 0) * (T.size : ℝ) *
              (P.cutR1 ^ (1 - P.c) / (r : ℝ) ^ (1 - P.c)) :=
          le_mul_of_one_le_right (mul_nonneg hL_nn (Nat.cast_nonneg _)) hratio
        have hstep2 : (P.linConst 1 0 1 + P.linConst 0 P.α 0) * (T.size : ℝ) *
              (P.cutR1 ^ (1 - P.c) / (r : ℝ) ^ (1 - P.c)) =
            ((P.linConst 1 0 1 + P.linConst 0 P.α 0) * P.cutR1 ^ (1 - P.c)) * (T.size : ℝ) /
              (r : ℝ) ^ (1 - P.c) := by ring
        have hstep3 : ((P.linConst 1 0 1 + P.linConst 0 P.α 0) * P.cutR1 ^ (1 - P.c)) *
              (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) ≤
            P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg _)) hr_pow_pos.le
        linarith
      linarith

/-- Stronger form of `sepTree_cut_bound` when `1 ≤ r ≤ T.size`. -/
theorem sepTree_cut_bound_of_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ T.size) :
    (T.truncLeafCount r : ℝ) + (T.truncSepSum r : ℝ) ≤
      (1 + P.cutConst) * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by
  have h1 := sepTree_cut_bound h hr1
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ (1 - P.c) := Real.rpow_pos_of_pos hr_pos _
  have hr_pow_le : (r : ℝ) ^ (1 - P.c) ≤ (T.size : ℝ) := by
    have hpow : (r : ℝ) ^ (1 - P.c) ≤ (r : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge1 (by linarith [P.hc0])
    rw [Real.rpow_one] at hpow
    exact hpow.trans (by exact_mod_cast hrn)
  have h1_le : 1 ≤ (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := (one_le_div hr_pow_pos).mpr hr_pow_le
  have hsplit : (1 + P.cutConst) * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) =
      (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) +
        P.cutConst * (T.size : ℝ) / (r : ℝ) ^ (1 - P.c) := by ring
  linarith

/-! ### `O(n^{1 + c})` Recurrence Bound for Lemma 17 -/

/-- Threshold above which `(s')^c * (1 + α p^{c - 1}) ≤ (1 + (s')^c) / 2 < 1`. -/
noncomputable def SepParams.matchThresh (P : SepParams) : ℝ :=
  max 1 ((2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹))

/-- Universal constant `matchConst(P)` in `∑_w |S_w| * |V_w| ≤ matchConst(P) * |V|^{1 + c}`. -/
noncomputable def SepParams.matchConst (P : SepParams) : ℝ :=
  max (P.matchThresh * P.linConst 0 P.α 0) (2 * P.α / (1 - P.s' ^ P.c))

private theorem SepParams.s'_rpow_c_lt_one (P : SepParams) : P.s' ^ P.c < 1 :=
  Real.rpow_lt_one P.s'_pos.le P.s'_lt_one P.hc0

theorem SepParams.matchConst_pos (P : SepParams) : 0 < P.matchConst := by
  have h1 : 0 < 1 - P.s' ^ P.c := by linarith [P.s'_rpow_c_lt_one]
  exact lt_of_lt_of_le (div_pos (by linarith [P.hα]) h1) (le_max_right _ _)

/-- Divide-and-conquer work sum `∑_w |S_w| * |V_w|` for Lemma 17 is `O(n^{1 + c})`. -/
theorem sepTree_matching_recurrence_le {G : SimpleGraph V} {P : SepParams} {U : Finset V}
    {T : SepTree V} (h : IsSepHierarchyOn G P U T) :
    (T.sepTimesSizeSum : ℝ) ≤ P.matchConst * (T.size : ℝ) ^ (1 + P.c) := by
  have h1ms : 0 < 1 - P.s' ^ P.c := by linarith [P.s'_rpow_c_lt_one]
  have h1mc : 0 < 1 - P.c := by linarith [P.hc1]
  have hM_ge1 : 1 ≤ P.matchThresh := le_max_left _ _
  have hC_pos : 0 < P.matchConst := P.matchConst_pos
  induction h with
  | leaf _ _ _ =>
    simp only [SepTree.sepTimesSizeSum, Nat.cast_zero]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig hl_le hr_le
      hs_le htl htr ihl ihr =>
    have hfull := IsSepHierarchyOn.node hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep hbig
      hl_le hr_le hs_le htl htr
    by_cases hsmall : (vs.length : ℝ) ≤ P.matchThresh
    · have hle_prod : ∀ {U' : Finset V} {T' : SepTree V},
          IsSepHierarchyOn G P U' T' → (T'.size : ℝ) ≤ P.matchThresh →
          (T'.sepTimesSizeSum : ℝ) ≤ P.matchThresh * (T'.sepSum : ℝ) := by
        intro U' T' h' hsz'
        induction h' with
        | leaf _ _ _ => simp [SepTree.sepTimesSizeSum, SepTree.sepSum]
        | @node U' vs' l' r' s' tl' tr' hnd' hset' hl_nd' hr_nd' hs_nd' hlr' hls' hrs' hunion'
            hsep' hbig' hl_le' hr_le' hs_le' htl' htr' ihl' ihr' =>
          simp only [SepTree.size, SepTree.verts] at hsz'
          have hfull' := IsSepHierarchyOn.node hnd' hset' hl_nd' hr_nd' hs_nd' hlr' hls' hrs'
            hunion' hsep' hbig' hl_le' hr_le' hs_le' htl' htr'
          obtain ⟨_, hL', hR', _, _, _, _⟩ := node_children_bounds hfull'
          have h1 := ihl' (hL'.trans (by nlinarith [P.s'_lt_one, P.s'_pos]))
          have h2 := ihr' (hR'.trans (by nlinarith [P.s'_lt_one, P.s'_pos]))
          simp only [SepTree.sepTimesSizeSum, SepTree.sepSum, Nat.cast_add, Nat.cast_mul]
          have hs_nn : (0 : ℝ) ≤ (s'.length : ℝ) := Nat.cast_nonneg _
          nlinarith
      have h1 := hle_prod hfull hsmall
      have h2 := sepTree_sepSum_le hfull
      have hv1 : (1 : ℝ) ≤ (vs.length : ℝ) := by
        have := P.hp₀; exact_mod_cast (by omega : 1 ≤ vs.length)
      have hv_le_pow : (vs.length : ℝ) ≤ (vs.length : ℝ) ^ (1 + P.c) := by
        have := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith [P.hc0] : (1 : ℝ) ≤ 1 + P.c)
        rwa [Real.rpow_one] at this
      have hM_pos : 0 < P.matchThresh := lt_of_lt_of_le zero_lt_one hM_ge1
      have hC_ge1 : P.matchThresh * P.linConst 0 P.α 0 ≤ P.matchConst := le_max_left _ _
      have hlin_nn : 0 ≤ P.linConst 0 P.α 0 := P.linConst_nonneg le_rfl P.hα.le le_rfl
      have h3 : (SepTree.node vs l r s tl tr).sepTimesSizeSum ≤
          P.matchThresh * P.linConst 0 P.α 0 * (vs.length : ℝ) := by
        simp only [SepTree.size, SepTree.verts] at h2
        nlinarith
      have h4 : P.matchThresh * P.linConst 0 P.α 0 * (vs.length : ℝ) ≤
          P.matchConst * (vs.length : ℝ) ^ (1 + P.c) := by
        have ha : P.matchThresh * P.linConst 0 P.α 0 * (vs.length : ℝ) ≤
            P.matchConst * (vs.length : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge1 (Nat.cast_nonneg _)
        have hb : P.matchConst * (vs.length : ℝ) ≤
            P.matchConst * (vs.length : ℝ) ^ (1 + P.c) :=
          mul_le_mul_of_nonneg_left hv_le_pow hC_pos.le
        exact ha.trans hb
      exact h3.trans h4
    · push Not at hsmall
      obtain ⟨_, hL_le, hR_le, _, _, _, hsum_le⟩ := node_children_bounds hfull
      have hp_pos : (0 : ℝ) < (vs.length : ℝ) :=
        lt_of_lt_of_le zero_lt_one (hM_ge1.trans hsmall.le)
      have hpL_nn : (0 : ℝ) ≤ (tl.size : ℝ) := Nat.cast_nonneg _
      have hpR_nn : (0 : ℝ) ≤ (tr.size : ℝ) := Nat.cast_nonneg _
      have hL_pow : (tl.size : ℝ) ^ (1 + P.c) ≤
          (tl.size : ℝ) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
        have h1 : (tl.size : ℝ) ^ P.c ≤ (P.s' * (vs.length : ℝ)) ^ P.c :=
          Real.rpow_le_rpow hpL_nn hL_le P.hc0.le
        rw [Real.mul_rpow P.s'_pos.le hp_pos.le] at h1
        have h2 : (tl.size : ℝ) ^ (1 + P.c) = (tl.size : ℝ) * (tl.size : ℝ) ^ P.c := by
          rw [Real.rpow_one_add' hpL_nn (by linarith [P.hc0])]
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 hpL_nn
      have hR_pow : (tr.size : ℝ) ^ (1 + P.c) ≤
          (tr.size : ℝ) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
        have h1 : (tr.size : ℝ) ^ P.c ≤ (P.s' * (vs.length : ℝ)) ^ P.c :=
          Real.rpow_le_rpow hpR_nn hR_le P.hc0.le
        rw [Real.mul_rpow P.s'_pos.le hp_pos.le] at h1
        have h2 : (tr.size : ℝ) ^ (1 + P.c) = (tr.size : ℝ) * (tr.size : ℝ) ^ P.c := by
          rw [Real.rpow_one_add' hpR_nn (by linarith [P.hc0])]
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 hpR_nn
      have hαp : P.α * (vs.length : ℝ) ^ (P.c - 1) ≤ (1 - P.s' ^ P.c) / 2 := by
        have hge : (2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹) ≤ (vs.length : ℝ) :=
          (le_max_right _ _).trans hsmall.le
        have hbase_pos : 0 < 2 * P.α / (1 - P.s' ^ P.c) :=
          div_pos (by linarith [P.hα]) h1ms
        have hpow : 2 * P.α / (1 - P.s' ^ P.c) ≤ (vs.length : ℝ) ^ (1 - P.c) := by
          have h1 : ((2 * P.α / (1 - P.s' ^ P.c)) ^ ((1 - P.c)⁻¹)) ^ (1 - P.c) ≤
              (vs.length : ℝ) ^ (1 - P.c) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hge h1mc.le
          rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ h1mc.ne', Real.rpow_one] at h1
          exact h1
        have hneg : (vs.length : ℝ) ^ (P.c - 1) = ((vs.length : ℝ) ^ (1 - P.c))⁻¹ := by
          rw [← Real.rpow_neg hp_pos.le]; congr 1; ring
        rw [hneg]
        have hmul : 2 * P.α * ((vs.length : ℝ) ^ (1 - P.c))⁻¹ ≤ 1 - P.s' ^ P.c := by
          rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)]
          have := (div_le_iff₀ h1ms).mp hpow
          linarith
        linarith
      have hα_pc : P.α * (vs.length : ℝ) ^ P.c ≤ ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hαp hp_pos.le
        have heq : P.α * (vs.length : ℝ) ^ (P.c - 1) * (vs.length : ℝ) =
            P.α * (vs.length : ℝ) ^ P.c := by
          rw [mul_assoc, ← Real.rpow_add_one hp_pos.ne']; congr 2; ring
        linarith
      have hsc_pos : 0 < P.s' ^ P.c := Real.rpow_pos_of_pos P.s'_pos _
      have hsc_lt1 : P.s' ^ P.c < 1 := P.s'_rpow_c_lt_one
      have hsum_pow : (tl.size : ℝ) ^ (1 + P.c) + (tr.size : ℝ) ^ (1 + P.c) ≤
          ((1 + P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c) := by
        have h1 : ((tl.size : ℝ) + (tr.size : ℝ)) * (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) ≤
            ((vs.length : ℝ) + ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ)) *
              (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hsc_pos.le (Real.rpow_nonneg hp_pos.le _))
          linarith
        have hcoef : (1 + (1 - P.s' ^ P.c) / 2) * P.s' ^ P.c ≤ (1 + P.s' ^ P.c) / 2 := by
          nlinarith [sq_nonneg (1 - P.s' ^ P.c)]
        have hp_split :
            (vs.length : ℝ) * (vs.length : ℝ) ^ P.c = (vs.length : ℝ) ^ (1 + P.c) := by
          rw [Real.rpow_one_add' hp_pos.le (by linarith [P.hc0])]
        have hp1c_nn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg hp_pos.le _
        have h2 : ((vs.length : ℝ) + ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ)) *
              (P.s' ^ P.c * (vs.length : ℝ) ^ P.c) =
            ((1 + (1 - P.s' ^ P.c) / 2) * P.s' ^ P.c) * (vs.length : ℝ) ^ (1 + P.c) := by
          rw [← hp_split]; ring
        have h3 : ((1 + (1 - P.s' ^ P.c) / 2) * P.s' ^ P.c) * (vs.length : ℝ) ^ (1 + P.c) ≤
            ((1 + P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c) :=
          mul_le_mul_of_nonneg_right hcoef hp1c_nn
        linarith
      have hself : (s.length : ℝ) * (vs.length : ℝ) ≤ P.α * (vs.length : ℝ) ^ (1 + P.c) := by
        have h1 := mul_le_mul_of_nonneg_right hs_le hp_pos.le
        have h2 : P.α * (vs.length : ℝ) ^ P.c * (vs.length : ℝ) =
            P.α * (vs.length : ℝ) ^ (1 + P.c) := by
          rw [mul_assoc, mul_comm ((vs.length : ℝ) ^ P.c),
            ← Real.rpow_one_add' hp_pos.le (by linarith [P.hc0])]
        linarith
      have hC_ge2 : P.α ≤ P.matchConst * ((1 - P.s' ^ P.c) / 2) := by
        have hge : 2 * P.α / (1 - P.s' ^ P.c) ≤ P.matchConst := le_max_right _ _
        have hmul := (div_le_iff₀ h1ms).mp hge
        linarith
      have hp1c_nn : 0 ≤ (vs.length : ℝ) ^ (1 + P.c) := Real.rpow_nonneg hp_pos.le _
      have hC_step : P.matchConst * ((tl.size : ℝ) ^ (1 + P.c) + (tr.size : ℝ) ^ (1 + P.c)) ≤
          P.matchConst * (((1 + P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c)) :=
        mul_le_mul_of_nonneg_left hsum_pow hC_pos.le
      have hC2_mul : P.α * (vs.length : ℝ) ^ (1 + P.c) ≤
          P.matchConst * ((1 - P.s' ^ P.c) / 2) * (vs.length : ℝ) ^ (1 + P.c) :=
        mul_le_mul_of_nonneg_right hC_ge2 hp1c_nn
      simp only [SepTree.sepTimesSizeSum, SepTree.size, SepTree.verts, Nat.cast_add,
        Nat.cast_mul] at ihl ihr hC_step ⊢
      linarith

end HierarchyPredicate

end Papers.arxiv_1607_02184

