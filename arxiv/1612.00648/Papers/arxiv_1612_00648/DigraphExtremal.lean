module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua You, Man Yang, JInxi Li, Liyong Ren,
   "Spectrum of a class of matrices and its applications", arXiv:1612.00648,
   https://arxiv.org/abs/1612.00648. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1612_00648.DigraphSpectra

/-!
# Complete Symmetric Digraphs, Directed Cycles, and Extremal Spectral Bounds

This module formalizes the complete symmetric digraph and directed cycle spectral radius
evaluations and extremal characterizations (Corollaries 2.5 and 2.6) of Lihua You, Man Yang,
Jinxi Li, and Liyong Ren, *Spectrum of a class of matrices and its applications*
(`arXiv:1612.00648v1`), in Lean under standard Lean axioms.

## Main declarations

- **Complete symmetric digraph bounds**:
  `isStronglyConnected_top_loopless`, `nonempty_iso_top_loopless_iff_eq`,
  `spectralRadii_top_loopless`, `digraph_adjSpectralRadius_le_card_sub_one`,
  `digraph_signlessLapSpectralRadius_le_two_mul_card_sub_two`,
  `card_sub_one_le_digraph_distSpectralRadius`,
  `two_mul_card_sub_two_le_digraph_distSignlessLapSpectralRadius`, and `digraph_complete_bounds`.
- **Directed cycle bounds**:
  `isStronglyConnected_directedCycle`, `spectralRadii_directedCycle`,
  `one_le_digraph_adjSpectralRadius`, `two_le_digraph_signlessLapSpectralRadius`,
  `digraph_distSpectralRadius_le_card_mul_sub_one_div_two`,
  `digraph_distSignlessLapSpectralRadius_le_card_mul_sub_one`, and `digraph_cycle_bounds`.

## Source correspondence

All references below correspond to `main.tex` (`arXiv:1612.00648v1`,
lines 244–281):
- Line 244 & Corollary 2.5: `spectralRadii_top_loopless` and
  `digraph_complete_bounds` (with individual iff characterizations).
- Line 245 & Corollary 2.6: `spectralRadii_directedCycle` and
  `digraph_cycle_bounds` (under the standing simple-digraph regime `2 ≤ Fintype.card V`, where a
  directed cycle on `n` vertices is loopless).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_1612_00648

section CompleteAndCycleBounds

/-- The complete loopless symmetric digraph `(⊤ : Digraph V).loopless` is strongly connected. -/
theorem isStronglyConnected_top_loopless {V : Type*} :
    (⊤ : Digraph V).loopless.IsStronglyConnected := fun u v ↦ by
  by_cases huv : u = v
  · exact huv ▸ .refl
  · exact .single ⟨trivial, huv⟩

/-- A digraph `D` on `V` is isomorphic to `(⊤ : Digraph V).loopless` if and only if
`D = (⊤ : Digraph V).loopless`. -/
theorem nonempty_iso_top_loopless_iff_eq {V : Type*} {D : Digraph V} :
    Nonempty (D.Iso (⊤ : Digraph V).loopless) ↔ D = (⊤ : Digraph V).loopless := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun h ↦ h ▸ ⟨RelIso.refl _⟩⟩
  ext u v
  have h1 : D.Adj u v ↔ (⊤ : Digraph V).loopless.Adj (φ u) (φ v) := φ.map_rel_iff.symm
  rw [h1, Digraph.loopless_adj, Digraph.loopless_adj]
  simp [φ.injective.ne_iff]

private lemma outDegree_top_loopless {V : Type*} [Fintype V] (u : V) :
    (⊤ : Digraph V).loopless.outDegree u = Fintype.card V - 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hfilt : (Finset.univ.filter fun v : V ↦ (⊤ : Digraph V).loopless.Adj u v) =
      Finset.univ.erase u := by
    ext v
    simp [ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private lemma transmission_top_loopless {V : Type*} [Fintype V] (u : V) :
    digraphTransmission (⊤ : Digraph V).loopless u = Fintype.card V - 1 := by
  classical
  rw [digraphTransmission_def]
  have hdist : ∀ v : V, (⊤ : Digraph V).loopless.dist u v = if u = v then 0 else 1 := fun v ↦ by
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      exact isStronglyConnected_top_loopless.dist_eq_one_of_adj_of_ne ⟨trivial, huv⟩ huv
  simp_rw [hdist]
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hfilt : (Finset.univ.filter fun v : V ↦ ¬ u = v) = Finset.univ.erase u := by
    ext v
    simp [ne_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- Exact spectral radii of `(⊤ : Digraph V).loopless` on a nonempty finite vertex type:
`ρ = ρ^D = |V| - 1` and `q = q^D = 2(|V| - 1)`. -/
theorem spectralRadii_top_loopless {V : Type*} [Fintype V] [Nonempty V] :
    digraphAdjSpectralRadius (⊤ : Digraph V).loopless = (Fintype.card V : ℝ) - 1 ∧
      digraphSignlessLapSpectralRadius (⊤ : Digraph V).loopless =
        2 * (Fintype.card V : ℝ) - 2 ∧
      digraphDistSpectralRadius (⊤ : Digraph V).loopless = (Fintype.card V : ℝ) - 1 ∧
      digraphDistSignlessLapSpectralRadius (⊤ : Digraph V).loopless =
        2 * (Fintype.card V : ℝ) - 2 := by
  have hc : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphAdjMatrix_nonneg _) fun u ↦ ?_
    rw [matrixRowSum_def, Digraph.sum_adjMatrix_row, outDegree_top_loopless, hc]
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphSignlessLapMatrix_nonneg _) fun u ↦ ?_
    rw [matrixRowSum_digraphSignlessLapMatrix, outDegree_top_loopless, hc]
    ring
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphDistMatrix_nonneg _) fun u ↦ ?_
    rw [matrixRowSum_digraphDistMatrix, transmission_top_loopless, hc]
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphDistSignlessLapMatrix_nonneg _)
      fun u ↦ ?_
    rw [matrixRowSum_digraphDistSignlessLapMatrix, transmission_top_loopless, hc]
    ring

/-- Adjacency spectral radius upper bound `ρ(D) ≤ |V| - 1` for loopless finite digraphs, with
equality on strongly connected digraphs iff `D ≅ K_n↔`. -/
theorem digraph_adjSpectralRadius_le_card_sub_one {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hloop : D.IsLoopless) :
    digraphAdjSpectralRadius D ≤ (Fintype.card V : ℝ) - 1 ∧
      (D.IsStronglyConnected →
        (digraphAdjSpectralRadius D = (Fintype.card V : ℝ) - 1 ↔
          Nonempty (D.Iso (⊤ : Digraph V).loopless))) := by
  have hle : D ≤ (⊤ : Digraph V).loopless := fun u v huv ↦ ⟨trivial, hloop.ne_of_adj huv⟩
  rw [← spectralRadii_top_loopless.1, nonempty_iso_top_loopless_iff_eq]
  exact ⟨(digraph_adj_signlessLap_mono hle).1, fun _ ↦
    digraphAdjSpectralRadius_eq_iff_eq_of_le (Digraph.isLoopless_loopless _)
      isStronglyConnected_top_loopless hle⟩

/-- Signless Laplacian spectral radius upper bound `q(D) ≤ 2|V| - 2` for loopless finite digraphs,
with equality on strongly connected digraphs iff `D ≅ K_n↔`. -/
theorem digraph_signlessLapSpectralRadius_le_two_mul_card_sub_two {V : Type*} [Fintype V]
    [Nonempty V] {D : Digraph V} (hloop : D.IsLoopless) :
    digraphSignlessLapSpectralRadius D ≤ 2 * (Fintype.card V : ℝ) - 2 ∧
      (D.IsStronglyConnected →
        (digraphSignlessLapSpectralRadius D = 2 * (Fintype.card V : ℝ) - 2 ↔
          Nonempty (D.Iso (⊤ : Digraph V).loopless))) := by
  have hle : D ≤ (⊤ : Digraph V).loopless := fun u v huv ↦ ⟨trivial, hloop.ne_of_adj huv⟩
  rw [← spectralRadii_top_loopless.2.1, nonempty_iso_top_loopless_iff_eq]
  exact ⟨(digraph_adj_signlessLap_mono hle).2, fun _ ↦
    digraphSignlessLapSpectralRadius_eq_iff_eq_of_le (Digraph.isLoopless_loopless _)
      isStronglyConnected_top_loopless hle⟩

/-- Distance spectral radius lower bound `|V| - 1 ≤ ρ^D(D)` for loopless strongly connected finite
digraphs, with equality iff `D ≅ K_n↔`. -/
theorem card_sub_one_le_digraph_distSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) :
    (Fintype.card V : ℝ) - 1 ≤ digraphDistSpectralRadius D ∧
      (digraphDistSpectralRadius D = (Fintype.card V : ℝ) - 1 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless)) := by
  have hle : D ≤ (⊤ : Digraph V).loopless := fun u v huv ↦ ⟨trivial, hloop.ne_of_adj huv⟩
  rw [← spectralRadii_top_loopless.2.2.1, nonempty_iso_top_loopless_iff_eq, eq_comm]
  exact ⟨(digraph_dist_distSignlessLap_anti hD hle).1,
    digraphDistSpectralRadius_eq_iff_eq_of_le (Digraph.isLoopless_loopless _) hD hle⟩

/-- Distance signless Laplacian spectral radius lower bound `2|V| - 2 ≤ q^D(D)` for loopless
strongly connected finite digraphs, with equality iff `D ≅ K_n↔`. -/
theorem two_mul_card_sub_two_le_digraph_distSignlessLapSpectralRadius {V : Type*} [Fintype V]
    [Nonempty V] {D : Digraph V} (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) :
    2 * (Fintype.card V : ℝ) - 2 ≤ digraphDistSignlessLapSpectralRadius D ∧
      (digraphDistSignlessLapSpectralRadius D = 2 * (Fintype.card V : ℝ) - 2 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless)) := by
  have hle : D ≤ (⊤ : Digraph V).loopless := fun u v huv ↦ ⟨trivial, hloop.ne_of_adj huv⟩
  rw [← spectralRadii_top_loopless.2.2.2, nonempty_iso_top_loopless_iff_eq, eq_comm]
  exact ⟨(digraph_dist_distSignlessLap_anti hD hle).2,
    digraphDistSignlessLapSpectralRadius_eq_iff_eq_of_le (Digraph.isLoopless_loopless _) hD hle⟩

/-- Combined complete-digraph extremal bounds and equality characterizations for a loopless
strongly connected finite digraph `D` on `n = Fintype.card V ≥ 1` vertices. -/
theorem digraph_complete_bounds {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) :
    (digraphAdjSpectralRadius D ≤ (Fintype.card V : ℝ) - 1 ∧
      (digraphAdjSpectralRadius D = (Fintype.card V : ℝ) - 1 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless))) ∧
    (digraphSignlessLapSpectralRadius D ≤ 2 * (Fintype.card V : ℝ) - 2 ∧
      (digraphSignlessLapSpectralRadius D = 2 * (Fintype.card V : ℝ) - 2 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless))) ∧
    ((Fintype.card V : ℝ) - 1 ≤ digraphDistSpectralRadius D ∧
      (digraphDistSpectralRadius D = (Fintype.card V : ℝ) - 1 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless))) ∧
    (2 * (Fintype.card V : ℝ) - 2 ≤ digraphDistSignlessLapSpectralRadius D ∧
      (digraphDistSignlessLapSpectralRadius D = 2 * (Fintype.card V : ℝ) - 2 ↔
        Nonempty (D.Iso (⊤ : Digraph V).loopless))) :=
  ⟨⟨(digraph_adjSpectralRadius_le_card_sub_one hloop).1,
      (digraph_adjSpectralRadius_le_card_sub_one hloop).2 hD⟩,
    ⟨(digraph_signlessLapSpectralRadius_le_two_mul_card_sub_two hloop).1,
      (digraph_signlessLapSpectralRadius_le_two_mul_card_sub_two hloop).2 hD⟩,
    card_sub_one_le_digraph_distSpectralRadius hloop hD,
    two_mul_card_sub_two_le_digraph_distSignlessLapSpectralRadius hloop hD⟩

/-- For `1 ≤ n`, `Digraph.directedCycle n` is strongly connected. -/
theorem isStronglyConnected_directedCycle {n : ℕ} (hn : 1 ≤ n) :
    (Digraph.directedCycle n).IsStronglyConnected :=
  Digraph.isStronglyConnected_iff_quiver.mpr
    (Digraph.hasDirectedHamiltonCycle_cycle hn).isStronglyConnected

private lemma outDegree_directedCycle {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (Digraph.directedCycle n).outDegree i = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  have hlt : (i.val + 1) % n < n := Nat.mod_lt _ (by omega)
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ (Digraph.directedCycle n).Adj i j) =
      {⟨(i.val + 1) % n, hlt⟩} := by
    ext j
    simp [Fin.ext_iff, eq_comm]
  rw [hfilt, Finset.card_singleton]

private lemma arrowWalk_directedCycle_val_mod {n : ℕ} :
    ∀ {i j : Fin n} (p : TauCeti.ArrowWalk (Digraph.directedCycle n).AdjHom i j),
      (i.val + p.length) % n = j.val := by
  let : Quiver (Fin n) := ⟨(Digraph.directedCycle n).AdjHom⟩
  intro i j p
  induction p with
  | nil => simp [Nat.mod_eq_of_lt i.isLt]
  | @cons b c q e ih =>
    have he : (b.val + 1) % n = c.val := (Digraph.directedCycle_adj b c).mp e.down
    change (i.val + (q.cons e).length) % n = c.val
    rw [Quiver.Path.length_cons, ← Nat.add_assoc,
      ← Nat.mod_add_mod (i.val + q.length) n 1, ih, he]

private lemma exists_arrowWalk_directedCycle {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∀ k : ℕ, ∀ j : Fin n, (i.val + k) % n = j.val →
      ∃ p : TauCeti.ArrowWalk (Digraph.directedCycle n).AdjHom i j, p.length = k
  | 0, j, hj => by
    have hij : i = j := Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt] using hj)
    subst hij
    exact ⟨TauCeti.ArrowWalk.nil i, rfl⟩
  | k + 1, j, hj => by
    let b : Fin n := ⟨(i.val + k) % n, Nat.mod_lt _ (by omega)⟩
    obtain ⟨p, hp⟩ := exists_arrowWalk_directedCycle hn i k b rfl
    have hbc : (Digraph.directedCycle n).Adj b j := by
      simp only [Digraph.directedCycle_adj, b]
      rw [Nat.mod_add_mod, Nat.add_assoc, hj]
    exact ⟨TauCeti.ArrowWalk.cons p ⟨hbc⟩, congrArg Nat.succ hp⟩

private lemma dist_directedCycle {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (Digraph.directedCycle n).dist i j = (j.val + n - i.val) % n := by
  have hsc := isStronglyConnected_directedCycle hn
  let d : ℕ := (j.val + n - i.val) % n
  have hd_lt : d < n := Nat.mod_lt _ (by omega)
  have hid : (i.val + d) % n = j.val := by
    dsimp [d]
    rw [Nat.add_mod_mod, show i.val + (j.val + n - i.val) = j.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_arrowWalk_directedCycle hn i d j hid
    exact (hsc.dist_le_length p).trans_eq hp
  · obtain ⟨p, -, hp⟩ := hsc.exists_isPath_length_eq_dist i j
    have hmod := arrowWalk_directedCycle_val_mod p
    rw [← hp]
    by_contra hlt
    push Not at hlt
    have hp_lt : p.length < n := lt_trans hlt hd_lt
    have h1 : (i.val + p.length + (n - i.val)) % n = (j.val + (n - i.val)) % n := by
      rw [← Nat.mod_add_mod (i.val + p.length) n (n - i.val), hmod]
    have h2 : (i.val + p.length + (n - i.val)) % n = p.length := by
      rw [show i.val + p.length + (n - i.val) = p.length + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hp_lt]
    have h3 : (j.val + (n - i.val)) % n = d := by
      dsimp [d]
      rw [show j.val + (n - i.val) = j.val + n - i.val by omega]
    omega

private lemma sum_range_eq_mul_sub_one_div_two (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := Finset.sum_range_id_mul_two (m + 1)
    omega

private lemma transmission_directedCycle {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    2 * digraphTransmission (Digraph.directedCycle n) i = n * (n - 1) := by
  rw [digraphTransmission_def]
  let e : Fin n ≃ Fin n :=
    { toFun := fun j ↦ ⟨(j.val + n - i.val) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun k ↦ ⟨(k.val + i.val) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun j ↦ Fin.ext (by
        dsimp
        rw [Nat.mod_add_mod, show j.val + n - i.val + i.val = j.val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
      right_inv := fun k ↦ Fin.ext (by
        dsimp
        by_cases hlt : k.val + i.val < n
        · rw [Nat.mod_eq_of_lt hlt, show k.val + i.val + n - i.val = k.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        · have hge : n ≤ k.val + i.val := by omega
          have hlt2 : k.val + i.val - n < n := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
            show k.val + i.val - n + n - i.val = k.val by omega, Nat.mod_eq_of_lt k.isLt]) }
  have hsum : ∑ j : Fin n, (Digraph.directedCycle n).dist i j = ∑ k : Fin n, k.val :=
    Fintype.sum_equiv e _ _ fun j ↦ dist_directedCycle hn i j
  rw [hsum, Fin.sum_univ_eq_sum_range (fun m ↦ m) n, sum_range_eq_mul_sub_one_div_two]

/-- Exact spectral radii of `Digraph.directedCycle n` for `2 ≤ n`: `ρ = 1`, `q = 2`,
`ρ^D = n(n - 1) / 2`, and `q^D = n(n - 1)`. -/
theorem spectralRadii_directedCycle {n : ℕ} (hn : 2 ≤ n) :
    digraphAdjSpectralRadius (Digraph.directedCycle n) = 1 ∧
      digraphSignlessLapSpectralRadius (Digraph.directedCycle n) = 2 ∧
      digraphDistSpectralRadius (Digraph.directedCycle n) = (n : ℝ) * ((n : ℝ) - 1) / 2 ∧
      digraphDistSignlessLapSpectralRadius (Digraph.directedCycle n) =
        (n : ℝ) * ((n : ℝ) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hcast_mul : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphAdjMatrix_nonneg _) fun i ↦ ?_
    rw [matrixRowSum_def, Digraph.sum_adjMatrix_row, outDegree_directedCycle hn1, Nat.cast_one]
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphSignlessLapMatrix_nonneg _) fun i ↦ ?_
    rw [matrixRowSum_digraphSignlessLapMatrix, outDegree_directedCycle hn1, Nat.cast_one, mul_one]
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphDistMatrix_nonneg _) fun i ↦ ?_
    rw [matrixRowSum_digraphDistMatrix]
    have ht : 2 * (digraphTransmission (Digraph.directedCycle n) i : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← hcast_mul]
      exact_mod_cast transmission_directedCycle hn1 i
    linarith
  · refine realSpectralRadius_eq_of_matrixRowSum_eq (digraphDistSignlessLapMatrix_nonneg _)
      fun i ↦ ?_
    rw [matrixRowSum_digraphDistSignlessLapMatrix, ← hcast_mul]
    exact_mod_cast transmission_directedCycle hn1 i

private lemma nonempty_iso_directedCycle_of_outDegree_eq_one {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (hn : 1 ≤ Fintype.card V)
    (hout : ∀ v : V, D.outDegree v = 1) :
    Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V))) := by
  classical
  let n := Fintype.card V
  have huniq : ∀ u : V, ∃! w : V, D.Adj u w := fun u ↦ by
    have hcard : #{w : V | D.Adj u w} = 1 := by
      rw [← D.outDegree_eq_card_filter u, hout u]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    refine ⟨w, ?_, fun y hy ↦ ?_⟩
    · have hmem : w ∈ Finset.univ.filter (fun z : V ↦ D.Adj u z) := by simp [hw]
      exact (Finset.mem_filter.mp hmem).2
    · have hmem : y ∈ Finset.univ.filter (fun z : V ↦ D.Adj u z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      simpa [hw] using hmem
  choose f hf_adj hf_eq using huniq
  have hwalk_eq : ∀ {u v : V}, ReflTransGen D.Adj u v → ∃ k : ℕ, f^[k] u = v := by
    intro u v h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k, rfl⟩ := ih
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hf_eq _ y hxy]⟩
  obtain ⟨u₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have horbit : ∀ k : ℕ, ∃ r : Fin n, f^[k] u₀ = f^[r.val] u₀ := by
    intro k
    by_cases hk : k < n
    · exact ⟨⟨k, hk⟩, rfl⟩
    · let g : Fin (n + 1) → V := fun j ↦ f^[j.val] u₀
      have hnotinj : ¬ Function.Injective g := fun hinj ↦ by
        have hle := Fintype.card_le_of_injective g hinj
        rw [Fintype.card_fin] at hle
        omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
      wlog hab_lt : a.val < b.val generalizing a b
      · exact this b a hab_eq.symm hab_ne.symm (by omega)
      have hperiod : ∀ m : ℕ, a.val ≤ m → ∃ r < b.val, f^[m] u₀ = f^[r] u₀ := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro hm
          by_cases hmb : m < b.val
          · exact ⟨m, hmb, rfl⟩
          · let m' := m - (b.val - a.val)
            have hm'_lt : m' < m := by omega
            have hstep : f^[m] u₀ = f^[m'] u₀ := by
              have hsplit : m = (m - b.val) + b.val := by omega
              have hsplit' : m' = (m - b.val) + a.val := by omega
              rw [hsplit, Function.iterate_add_apply, show f^[b.val] u₀ = f^[a.val] u₀ from
                hab_eq.symm, ← Function.iterate_add_apply, ← hsplit']
            by_cases hm'_ge : a.val ≤ m'
            · obtain ⟨r, hr, hreq⟩ := ih m' hm'_lt hm'_ge
              exact ⟨r, hr, hstep.trans hreq⟩
            · exact ⟨m', by omega, hstep⟩
      obtain ⟨r, hr_lt, hreq⟩ := hperiod k (by omega)
      exact ⟨⟨r, by omega⟩, hreq⟩
  let g : Fin n → V := fun i ↦ f^[i.val] u₀
  have hsurj : Function.Surjective g := fun v ↦ by
    obtain ⟨k, rfl⟩ := hwalk_eq (hD u₀ v)
    obtain ⟨r, hr⟩ := horbit k
    exact ⟨r, hr.symm⟩
  have hbij : Function.Bijective g := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨hsurj, Fintype.card_fin n⟩
  let e : Fin n ≃ V := Equiv.ofBijective g hbij
  have hcycle : f^[n] u₀ = u₀ := by
    obtain ⟨r, hr⟩ := horbit n
    by_contra hne
    have hr_pos : 0 < r.val := by
      by_contra hr0
      have hr0' : r.val = 0 := by omega
      rw [hr0'] at hr
      exact hne hr
    let S : Set V := {v | ∃ i : Fin n, r.val ≤ i.val ∧ g i = v}
    have hS_closed : ∀ v ∈ S, ∀ w, D.Adj v w → w ∈ S := by
      rintro _ ⟨i, hi, rfl⟩ w hvw
      have hfw : w = f (g i) := hf_eq (g i) w hvw
      rw [hfw]
      by_cases hlast : i.val + 1 < n
      · refine ⟨⟨i.val + 1, hlast⟩, Nat.le_trans hi (Nat.le_succ i.val), ?_⟩
        change f^[i.val + 1] u₀ = f (f^[i.val] u₀)
        exact Function.iterate_succ_apply' f i.val u₀
      · have hilast : i.val + 1 = n := by omega
        refine ⟨r, le_rfl, ?_⟩
        calc
          g r = f^[r.val] u₀ := rfl
          _ = f^[n] u₀ := hr.symm
          _ = f^[i.val + 1] u₀ := by rw [hilast]
          _ = f (g i) := Function.iterate_succ_apply' f i.val u₀
    have hreach_S : ∀ {x y : V}, ReflTransGen D.Adj x y → x ∈ S → y ∈ S := by
      intro x y h hx
      induction h with
      | refl => exact hx
      | tail _ hzw ih => exact hS_closed _ ih _ hzw
    have hu₀_mem : u₀ ∈ S := hreach_S (hD (g r) u₀) ⟨r, le_rfl, rfl⟩
    obtain ⟨i, hi_ge, hi_eq⟩ := hu₀_mem
    have hi0 : i = ⟨0, hn⟩ := hbij.1 hi_eq
    have : i.val = 0 := congrArg Fin.val hi0
    omega
  have hadj_iff : ∀ i j : Fin n,
      (Digraph.directedCycle n).Adj i j ↔ D.Adj (e i) (e j) := fun i j ↦ by
    have hfe : f (e i) = e ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      change f (f^[i.val] u₀) = f^[(i.val + 1) % n] u₀
      rw [← Function.iterate_succ_apply' f i.val u₀]
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.val + 1 = n := by omega
        rw [Nat.succ_eq_add_one, heq, Nat.mod_self, hcycle]
        rfl
    constructor
    · intro hij
      rw [Digraph.directedCycle_adj] at hij
      have hj : j = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hij.symm
      rw [hj, ← hfe]
      exact hf_adj (e i)
    · intro hij
      have hej : e j = f (e i) := hf_eq (e i) (e j) hij
      rw [hfe] at hej
      have hj := e.injective hej
      rw [Digraph.directedCycle_adj]
      exact (congrArg Fin.val hj).symm
  exact ⟨{ toEquiv := e.symm
           map_rel_iff' := fun {u v} ↦ by
             simpa using hadj_iff (e.symm u) (e.symm v) }⟩

private lemma outDegree_pos_of_stronglyConnected_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) (u : V) :
    1 ≤ D.outDegree u := by
  let : Quiver V := ⟨D.AdjHom⟩
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p, -, hp⟩ := hD.exists_isPath_length_eq_dist u v
  have hpos : 0 < p.length := hp ▸ hD.dist_pos_of_ne huv.symm
  obtain ⟨w, e, _, _, _⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p
    (show p.length = (p.length - 1) + 1 by omega)
  exact D.outDegree_pos_iff.mpr ⟨w, e.down⟩

/-- Adjacency spectral radius lower bound `1 ≤ ρ(D)` for strongly connected finite digraphs on
`n = Fintype.card V ≥ 2` vertices, with equality iff `D ≅ C_n→`. -/
theorem one_le_digraph_adjSpectralRadius {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hn : 2 ≤ Fintype.card V) :
    1 ≤ digraphAdjSpectralRadius D ∧
      (digraphAdjSpectralRadius D = 1 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V)))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hrow : ∀ u : V, matrixRowSum (D.adjMatrix ℝ) u = (D.outDegree u : ℝ) := fun u ↦ by
    rw [matrixRowSum_def, Digraph.sum_adjMatrix_row]
  have hge1 : ∀ u : V, 1 ≤ matrixRowSum (D.adjMatrix ℝ) u := fun u ↦ by
    rw [hrow u]
    exact_mod_cast outDegree_pos_of_stronglyConnected_nontrivial hD u
  have hinf_ge1 : 1 ≤ Finset.univ.inf' Finset.univ_nonempty (matrixRowSum (D.adjMatrix ℝ)) :=
    Finset.le_inf' _ _ fun u _ ↦ hge1 u
  have h1_le : 1 ≤ digraphAdjSpectralRadius D :=
    hinf_ge1.trans (inf_matrixRowSum_le_realSpectralRadius (digraphAdjMatrix_nonneg D))
  refine ⟨h1_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · have hinf_eq : Finset.univ.inf' Finset.univ_nonempty (matrixRowSum (D.adjMatrix ℝ)) = 1 :=
      le_antisymm
        ((inf_matrixRowSum_le_realSpectralRadius (digraphAdjMatrix_nonneg D)).trans_eq heq)
        hinf_ge1
    have hconst := (realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff
      (isIrreducible_digraphAdjMatrix hD)).mp (.inl (heq.trans hinf_eq.symm))
    obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (matrixRowSum (D.adjMatrix ℝ))
    have hout1 : ∀ v : V, D.outDegree v = 1 := fun v ↦ by
      have hv : (D.outDegree v : ℝ) = 1 := by
        rw [← hrow v, hconst v u₀, ← hu₀, hinf_eq]
      exact_mod_cast hv
    exact nonempty_iso_directedCycle_of_outDegree_eq_one hD (by omega) hout1
  · rw [digraphAdjSpectralRadius_eq_of_iso φ, (spectralRadii_directedCycle hn).1]

/-- Signless Laplacian spectral radius lower bound `2 ≤ q(D)` for strongly connected finite
digraphs on `n = Fintype.card V ≥ 2` vertices, with equality iff `D ≅ C_n→`. -/
theorem two_le_digraph_signlessLapSpectralRadius {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hn : 2 ≤ Fintype.card V) :
    2 ≤ digraphSignlessLapSpectralRadius D ∧
      (digraphSignlessLapSpectralRadius D = 2 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V)))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hge2 : ∀ u : V, 2 ≤ matrixRowSum (digraphSignlessLapMatrix D) u := fun u ↦ by
    rw [matrixRowSum_digraphSignlessLapMatrix]
    have h1 : (1 : ℝ) ≤ (D.outDegree u : ℝ) := by
      exact_mod_cast outDegree_pos_of_stronglyConnected_nontrivial hD u
    linarith
  have hinf_ge2 :
      2 ≤ Finset.univ.inf' Finset.univ_nonempty (matrixRowSum (digraphSignlessLapMatrix D)) :=
    Finset.le_inf' _ _ fun u _ ↦ hge2 u
  have h2_le : 2 ≤ digraphSignlessLapSpectralRadius D :=
    hinf_ge2.trans (inf_matrixRowSum_le_realSpectralRadius (digraphSignlessLapMatrix_nonneg D))
  refine ⟨h2_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · have hinf_eq :
        Finset.univ.inf' Finset.univ_nonempty (matrixRowSum (digraphSignlessLapMatrix D)) = 2 :=
      le_antisymm
        ((inf_matrixRowSum_le_realSpectralRadius (digraphSignlessLapMatrix_nonneg D)).trans_eq heq)
        hinf_ge2
    have hconst := (realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff
      (isIrreducible_digraphSignlessLapMatrix hD)).mp (.inl (heq.trans hinf_eq.symm))
    obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (matrixRowSum (digraphSignlessLapMatrix D))
    have hout1 : ∀ v : V, D.outDegree v = 1 := fun v ↦ by
      have hv : 2 * (D.outDegree v : ℝ) = 2 := by
        rw [← matrixRowSum_digraphSignlessLapMatrix, hconst v u₀, ← hu₀, hinf_eq]
      have hv1 : (D.outDegree v : ℝ) = 1 := by linarith
      exact_mod_cast hv1
    exact nonempty_iso_directedCycle_of_outDegree_eq_one hD (by omega) hout1
  · rw [digraphSignlessLapSpectralRadius_eq_of_iso φ, (spectralRadii_directedCycle hn).2.1]

private lemma exists_prev_adj_of_path {V : Type*} {D : Digraph V} {u target : V} {k : ℕ}
    (p : TauCeti.ArrowWalk D.AdjHom u target) (hp : p.length = k + 1) :
    ∃ w : V, (∃ q : TauCeti.ArrowWalk D.AdjHom u w, q.length = k) ∧ D.Adj w target := by
  let : Quiver V := ⟨D.AdjHom⟩
  have aux : ∀ {t : V} (r : Quiver.Path u t), r.length = k + 1 →
      ∃ w : V, (∃ q : Quiver.Path u w, q.length = k) ∧ D.Adj w t := by
    intro t r hr
    cases r with
    | nil => simp at hr
    | @cons w _ q hadj =>
      have hq : q.length = k := by
        rw [Quiver.Path.length_cons] at hr
        omega
      exact ⟨w, ⟨q, hq⟩, hadj.down⟩
  exact aux p hp

private lemma transmission_bound_and_dipath {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hn : 1 ≤ Fintype.card V) (u : V) :
    2 * digraphTransmission D u ≤ Fintype.card V * (Fintype.card V - 1) ∧
      (2 * digraphTransmission D u = Fintype.card V * (Fintype.card V - 1) →
        ((D.distLayer u 1).ncard = 1 ∨ Fintype.card V = 1) ∧
        ∃ ψ : Fin (Fintype.card V) ≃ V,
          ψ ⟨0, hn⟩ = u ∧
          (∀ i : Fin (Fintype.card V), D.dist u (ψ i) = i.val) ∧
          ∀ (i : ℕ) (hi : i + 1 < Fintype.card V),
            D.Adj (ψ ⟨i, Nat.lt_of_succ_lt hi⟩) (ψ ⟨i + 1, hi⟩)) := by
  classical
  let n := Fintype.card V
  let e := D.ecc u
  have hsum_layers := hD.sum_ncard_distLayer_eq_card u
  have hlayer_pos : ∀ i ∈ Finset.range (e + 1), 1 ≤ (D.distLayer u i).ncard := fun i hi ↦
    (Set.ncard_pos (Set.toFinite _)).mpr
      (hD.distLayer_nonempty_of_le_ecc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have he_lt_n : e < n := by
    have hle : ∑ _i ∈ Finset.range (e + 1), 1 ≤
        ∑ i ∈ Finset.range (e + 1), (D.distLayer u i).ncard := Finset.sum_le_sum hlayer_pos
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hsum_layers] at hle
    omega
  have htr_layers : digraphTransmission D u =
      ∑ i ∈ Finset.range (e + 1), i * (D.distLayer u i).ncard := by
    rw [digraphTransmission_def]
    let s := Finset.range (e + 1)
    have hmaps : ∀ v ∈ (Finset.univ : Finset V), D.dist u v ∈ s := fun v _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hD.dist_le_ecc u v))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib : (Finset.univ.filter fun v : V ↦ D.dist u v = i) = (D.distLayer u i).toFinset := by
      ext v
      simp [hD.mem_distLayer_iff_dist]
    rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const, hfib,
      ← Set.ncard_eq_toFinset_card' _, smul_eq_mul, mul_comm]
  have hsplit_sum : ∑ i ∈ Finset.range (e + 1), i * (D.distLayer u i).ncard =
      (∑ i ∈ Finset.range (e + 1), i) +
        ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hc1 := hlayer_pos i hi
    zify [hc1]
    ring
  have hexcess_sum : ∑ i ∈ Finset.range (e + 1), ((D.distLayer u i).ncard - 1) = n - (e + 1) := by
    have h1 : (∑ i ∈ Finset.range (e + 1), ((D.distLayer u i).ncard - 1)) + (e + 1) =
        ∑ i ∈ Finset.range (e + 1), (D.distLayer u i).ncard := by
      have h2 : ∑ i ∈ Finset.range (e + 1), (((D.distLayer u i).ncard - 1) + 1) =
          ∑ i ∈ Finset.range (e + 1), (D.distLayer u i).ncard :=
        Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hlayer_pos i hi)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h2
    rw [hsum_layers] at h1
    change _ = n - (e + 1)
    omega
  have hexcess_bound : ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1) ≤
      e * (n - (e + 1)) := by
    calc
      ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1)
          ≤ ∑ i ∈ Finset.range (e + 1), e * ((D.distLayer u i).ncard - 1) :=
            Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = e * ∑ i ∈ Finset.range (e + 1), ((D.distLayer u i).ncard - 1) :=
            (Finset.mul_sum _ _ _).symm
      _ = e * (n - (e + 1)) := by rw [hexcess_sum]
  have hrange_split : ∑ j ∈ Finset.range n, j =
      (∑ j ∈ Finset.range (e + 1), j) + ∑ j ∈ Finset.Ico (e + 1) n, j :=
    (Finset.sum_range_add_sum_Ico (fun j ↦ j) (by omega)).symm
  have hico_ge : (e + 1) * (n - (e + 1)) ≤ ∑ j ∈ Finset.Ico (e + 1) n, j := by
    calc
      (e + 1) * (n - (e + 1)) = ∑ _j ∈ Finset.Ico (e + 1) n, (e + 1) := by
        simp [Nat.card_Ico, mul_comm]
      _ ≤ ∑ j ∈ Finset.Ico (e + 1) n, j :=
        Finset.sum_le_sum fun j hj ↦ (Finset.mem_Ico.mp hj).1
  have hmul_add : e * (n - (e + 1)) + (n - (e + 1)) = (e + 1) * (n - (e + 1)) := by ring
  have hslack : digraphTransmission D u + (n - (e + 1)) ≤ ∑ j ∈ Finset.range n, j := by
    rw [htr_layers, hsplit_sum, hrange_split]
    have hsum1 := hexcess_bound
    have hsum2 := hico_ge
    linarith
  have h2range : 2 * ∑ j ∈ Finset.range n, j = n * (n - 1) :=
    sum_range_eq_mul_sub_one_div_two n
  have hmain_le : 2 * digraphTransmission D u ≤ n * (n - 1) := by
    have hzero : 0 ≤ n - (e + 1) := Nat.zero_le _
    linarith [hslack, h2range, hzero]
  refine ⟨hmain_le, fun hmain_eq ↦ ?_⟩
  have hgap : n - (e + 1) = 0 := by
    have h2eq : 2 * digraphTransmission D u = 2 * ∑ j ∈ Finset.range n, j :=
      hmain_eq.trans h2range.symm
    have htr_eq : digraphTransmission D u = ∑ j ∈ Finset.range n, j := by omega
    have h1 : digraphTransmission D u = (∑ j ∈ Finset.range (e + 1), j) +
        ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1) := by
      rw [htr_layers, hsplit_sum]
    have h2 : ∑ j ∈ Finset.range n, j = (∑ j ∈ Finset.range (e + 1), j) +
        ∑ j ∈ Finset.Ico (e + 1) n, j := hrange_split
    have hmatch : ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1) =
        ∑ j ∈ Finset.Ico (e + 1) n, j := by
      linarith [htr_eq, h1, h2]
    have hsum_eq : ∑ j ∈ Finset.Ico (e + 1) n, j = (e + 1) * (n - (e + 1)) := by
      have h3 : ∑ j ∈ Finset.Ico (e + 1) n, j ≤ e * (n - (e + 1)) := hmatch ▸ hexcess_bound
      have h4 := hico_ge
      nlinarith
    by_contra hne0
    have hpos_gap : 0 < n - (e + 1) := Nat.pos_of_ne_zero hne0
    have hlt1 : e + 1 < n := by omega
    by_cases h1 : e + 1 = n - 1
    · have hico_eq : Finset.Ico (e + 1) n = {e + 1} := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hex_le : ∑ i ∈ Finset.range (e + 1), i * ((D.distLayer u i).ncard - 1) ≤ e := by
        simpa [show n - (e + 1) = 1 by omega] using hexcess_bound
      rw [hmatch, hico_eq, Finset.sum_singleton] at hex_le
      omega
    · have hstrict : (e + 1) * (n - (e + 1)) < ∑ j ∈ Finset.Ico (e + 1) n, j := by
        let f1 : ℕ → ℕ := fun _ ↦ e + 1
        have hle_all : ∀ j ∈ Finset.Ico (e + 1) n, f1 j ≤ j := fun j hj ↦
          (Finset.mem_Ico.mp hj).1
        have hlast_mem : n - 1 ∈ Finset.Ico (e + 1) n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hlt_last : f1 (n - 1) < n - 1 := by
          dsimp [f1]
          omega
        have hlt_sum : ∑ _j ∈ Finset.Ico (e + 1) n, (e + 1) < ∑ j ∈ Finset.Ico (e + 1) n, j :=
          Finset.sum_lt_sum hle_all ⟨n - 1, hlast_mem, hlt_last⟩
        have hcard_ico : ∑ _j ∈ Finset.Ico (e + 1) n, (e + 1) = (e + 1) * (n - (e + 1)) := by
          simp [Nat.card_Ico, mul_comm]
        linarith
      exact hstrict.ne' hsum_eq
  have he_eq : e + 1 = n := by omega
  have hall_one : ∀ i < n, (D.distLayer u i).ncard = 1 := by
    intro i hi
    have hzero : ∑ j ∈ Finset.range (e + 1), ((D.distLayer u j).ncard - 1) = 0 := by
      rw [hexcess_sum, he_eq, Nat.sub_self]
    have hi_mem : i ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    have hsub0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem).trans hzero.le)
    have hge1 := hlayer_pos i hi_mem
    omega
  have hlayer1 : (D.distLayer u 1).ncard = 1 ∨ n = 1 := by
    by_cases hn2 : 2 ≤ n
    · exact .inl (hall_one 1 (by omega))
    · exact .inr (by omega)
  let dFun : V → Fin n := fun v ↦ ⟨D.dist u v, by
    have := hD.dist_le_ecc u v
    omega⟩
  have hd_surj : Function.Surjective dFun := fun i ↦ by
    obtain ⟨v, hv⟩ := hD.distLayer_nonempty_of_le_ecc (i := i.val) (by
      change i.val ≤ e
      have := i.isLt
      omega)
    exact ⟨v, Fin.ext ((hD.mem_distLayer_iff_dist).mp hv)⟩
  have hd_bij : Function.Bijective dFun :=
    (Fintype.bijective_iff_surjective_and_card dFun).mpr ⟨hd_surj, (Fintype.card_fin n).symm⟩
  let ψ : Fin n ≃ V := (Equiv.ofBijective dFun hd_bij).symm
  have hψ_dist : ∀ i : Fin n, D.dist u (ψ i) = i.val := fun i ↦ by
    have h := (Equiv.ofBijective dFun hd_bij).apply_symm_apply i
    exact congrArg Fin.val h
  have hψ0 : ψ ⟨0, hn⟩ = u := (hD.dist_eq_zero_iff.mp (hψ_dist ⟨0, hn⟩)).symm
  refine ⟨hlayer1, ψ, hψ0, hψ_dist, fun i hi ↦ ?_⟩
  obtain ⟨p, -, hp⟩ := hD.exists_isPath_length_eq_dist u (ψ ⟨i + 1, hi⟩)
  have hplen : p.length = i + 1 := hp.trans (hψ_dist ⟨i + 1, hi⟩)
  obtain ⟨w, ⟨q, hq_len⟩, hadj⟩ := exists_prev_adj_of_path p hplen
  have hdist_le : D.dist u w ≤ i := (hD.dist_le_length q).trans_eq hq_len
  have hdist_ge : i ≤ D.dist u w := by
    have htri := hD.dist_triangle u w (ψ ⟨i + 1, hi⟩)
    have hw1 := hD.dist_le_of_adj hadj
    have htarget := hψ_dist ⟨i + 1, hi⟩
    omega
  have hdist_eq : D.dist u w = i := le_antisymm hdist_le hdist_ge
  have hw_eq : w = ψ ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    apply (Equiv.ofBijective dFun hd_bij).injective
    rw [(Equiv.ofBijective dFun hd_bij).apply_symm_apply]
    exact Fin.ext hdist_eq
  exact hw_eq ▸ hadj

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x).val = x.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

private lemma zmod_finEquiv_symm_val {n : ℕ} [NeZero n] (s : ZMod n) :
    ((ZMod.finEquiv n).symm s).val = s.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

private lemma exists_lt_transmission_of_not_hamilton {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hD : D.IsStronglyConnected) (hn : 2 ≤ Fintype.card V)
    (hnot_cycle : ¬ D.HasDirectedHamiltonCycle) {u : V}
    (hu : 2 * digraphTransmission D u = Fintype.card V * (Fintype.card V - 1)) :
    ∃ w : V, 2 * digraphTransmission D w < Fintype.card V * (Fintype.card V - 1) := by
  let : Quiver V := ⟨D.AdjHom⟩
  have hn1 : 1 ≤ Fintype.card V := by omega
  obtain ⟨-, ψ, hψ0, _, hψ_path⟩ := (transmission_bound_and_dipath hD hn1 u).2 hu
  let vLast : V := ψ ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨p, -, _⟩ := hD.exists_isPath_length_eq_dist vLast u
  have hp_pos : 0 < p.length := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have heq := Quiver.Path.eq_of_length_zero p h0
    have hidx := ψ.injective (heq.trans hψ0.symm)
    have : Fintype.card V - 1 = 0 := congrArg Fin.val hidx
    omega
  generalize hstart : vLast = s at p hp_pos
  cases p with
  | nil => simp at hp_pos
  | @cons w _ q hadj_wu =>
    have hwu : w ≠ u := hloop.ne_of_adj hadj_wu.down
    let k : Fin (Fintype.card V) := ψ.symm w
    have hwk : ψ k = w := ψ.apply_symm_apply w
    have hk_ne_last : k.val + 1 < Fintype.card V := by
      by_contra hge
      have hk_last : k = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by
        have hlt := k.isLt
        dsimp
        omega)
      have hw_last : w = vLast := hwk.symm.trans (congrArg ψ hk_last)
      apply hnot_cycle
      rw [Digraph.hasDirectedHamiltonCycle_iff]
      have : NeZero (Fintype.card V) := ⟨by omega⟩
      let g : ZMod (Fintype.card V) ≃ V :=
        (ZMod.finEquiv (Fintype.card V)).symm.toEquiv.trans ψ
      refine ⟨g, fun t ↦ ?_⟩
      let i : Fin (Fintype.card V) := (ZMod.finEquiv (Fintype.card V)).symm t
      let j : Fin (Fintype.card V) := (ZMod.finEquiv (Fintype.card V)).symm (t + 1)
      change D.Adj (ψ i) (ψ j)
      have hij_val : j.val = (i.val + 1) % Fintype.card V := by
        rw [zmod_finEquiv_symm_val (t + 1), ZMod.val_add, zmod_finEquiv_symm_val t,
          ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
      by_cases hi_lt : i.val + 1 < Fintype.card V
      · have hj_eq : j = ⟨i.val + 1, hi_lt⟩ := Fin.ext (by rw [hij_val, Nat.mod_eq_of_lt hi_lt])
        rw [hj_eq]
        exact hψ_path i.val hi_lt
      · have hi_eq : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by
          have hlt := i.isLt
          dsimp
          omega)
        have hj_eq : j = ⟨0, hn1⟩ := Fin.ext (by
          rw [hij_val, show i.val + 1 = Fintype.card V by
            have hlt := i.isLt
            omega, Nat.mod_self])
        have hv : ψ ⟨Fintype.card V - 1, by omega⟩ = w := hw_last.symm
        rw [hi_eq, hj_eq, hψ0, hv]
        exact hadj_wu.down
    have hadj_next : D.Adj w (ψ ⟨k.val + 1, hk_ne_last⟩) := by
      simpa only [hwk] using hψ_path k.val hk_ne_last
    have hnext_ne_u : ψ ⟨k.val + 1, hk_ne_last⟩ ≠ u := fun hEq ↦ by
      have hidx := ψ.injective (hEq.trans hψ0.symm)
      have : k.val + 1 = 0 := congrArg Fin.val hidx
      omega
    have hnext_ne_w : ψ ⟨k.val + 1, hk_ne_last⟩ ≠ w := (hloop.ne_of_adj hadj_next).symm
    have h2_layer : 2 ≤ (D.distLayer w 1).ncard := by
      have hsub : ({u, ψ ⟨k.val + 1, hk_ne_last⟩} : Set V) ⊆ D.distLayer w 1 := by
        rintro x (rfl | rfl)
        · exact (hD.mem_distLayer_iff_dist).mpr (hD.dist_eq_one_of_adj_of_ne hadj_wu.down hwu)
        · exact (hD.mem_distLayer_iff_dist).mpr
            (hD.dist_eq_one_of_adj_of_ne hadj_next hnext_ne_w.symm)
      have hpair : ({u, ψ ⟨k.val + 1, hk_ne_last⟩} : Set V).ncard = 2 :=
        Set.ncard_pair hnext_ne_u.symm
      exact hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    refine ⟨w, lt_of_le_of_ne (transmission_bound_and_dipath hD hn1 w).1 fun hw_eq ↦ ?_⟩
    rcases ((transmission_bound_and_dipath hD hn1 w).2 hw_eq).1 with h1 | hcard1 <;> omega

private lemma exists_cycle_embedding_of_hamilton {V : Type*} [Fintype V] {D : Digraph V}
    (hham : D.HasDirectedHamiltonCycle) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      D.mapEquiv e.symm ≥ Digraph.directedCycle (Fintype.card V) := by
  rw [Digraph.hasDirectedHamiltonCycle_iff] at hham
  obtain ⟨ψ, hψ⟩ := hham
  have hpos : 0 < Fintype.card V := by
    by_contra h0
    have hfin : Finite (ZMod (Fintype.card V)) := Finite.of_equiv V ψ.symm
    rw [show Fintype.card V = 0 by omega] at hfin
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ) hfin
  have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
  let e : Fin (Fintype.card V) ≃ V :=
    (ZMod.finEquiv (Fintype.card V)).toEquiv.trans ψ
  refine ⟨e, fun i j hij ↦ ?_⟩
  rw [Digraph.directedCycle_adj] at hij
  rw [Digraph.mapEquiv_adj, Equiv.symm_symm]
  have hcast : ∀ x : Fin (Fintype.card V),
      ZMod.finEquiv (Fintype.card V) x = (x.val : ZMod (Fintype.card V)) := fun x ↦ by
    apply ZMod.val_injective
    rw [zmod_finEquiv_val x, ZMod.val_natCast_of_lt x.isLt]
  have hj_zmod : ZMod.finEquiv (Fintype.card V) j =
      ZMod.finEquiv (Fintype.card V) i + 1 := by
    rw [hcast i, hcast j, ← hij, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
  change D.Adj (ψ (ZMod.finEquiv (Fintype.card V) i))
    (ψ (ZMod.finEquiv (Fintype.card V) j))
  rw [hj_zmod]
  exact hψ _

/-- Distance spectral radius upper bound `ρ^D(D) ≤ n(n - 1) / 2` for loopless strongly connected
finite digraphs on `n = Fintype.card V ≥ 2` vertices, with equality iff `D ≅ C_n→`. -/
theorem digraph_distSpectralRadius_le_card_mul_sub_one_div_two {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card V) :
    digraphDistSpectralRadius D ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ∧
      (digraphDistSpectralRadius D =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V)))) := by
  let n := Fintype.card V
  let B : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hrow_le : ∀ u : V, matrixRowSum (digraphDistMatrix D) u ≤ B := fun u ↦ by
    rw [matrixRowSum_digraphDistMatrix]
    have h2 : 2 * (digraphTransmission D u : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← hcast]
      exact_mod_cast (transmission_bound_and_dipath hD hn1 u).1
    dsimp [B]
    linarith
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (matrixRowSum (digraphDistMatrix D)) ≤ B :=
    Finset.sup'_le _ _ fun u _ ↦ hrow_le u
  have hρ_le : digraphDistSpectralRadius D ≤ B :=
    (realSpectralRadius_le_sup_matrixRowSum (digraphDistMatrix_nonneg D)).trans hsup_le
  refine ⟨hρ_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · by_cases hham : D.HasDirectedHamiltonCycle
    · obtain ⟨e, hge⟩ := exists_cycle_embedding_of_hamilton hham
      let D' := D.mapEquiv e.symm
      have hD'_loop : D'.IsLoopless := (D.isoMapEquiv e.symm).isLoopless_iff.mp hloop
      have hρ_D' : digraphDistSpectralRadius D' =
          digraphDistSpectralRadius (Digraph.directedCycle n) := by
        rw [← digraphDistSpectralRadius_eq_of_iso (D.isoMapEquiv e.symm), heq,
          (spectralRadii_directedCycle hn).2.2.1]
      have hEq_D' : Digraph.directedCycle n = D' :=
        (digraphDistSpectralRadius_eq_iff_eq_of_le hD'_loop
          (isStronglyConnected_directedCycle hn1) hge).mp hρ_D'
      exact ⟨(D.isoMapEquiv e.symm).trans (hEq_D' ▸ RelIso.refl _)⟩
    · exfalso
      have hsup_eq :
          Finset.univ.sup' Finset.univ_nonempty (matrixRowSum (digraphDistMatrix D)) = B := by
        refine le_antisymm hsup_le ?_
        have h1 := realSpectralRadius_le_sup_matrixRowSum (digraphDistMatrix_nonneg D)
        rw [← digraphDistSpectralRadius_def, heq] at h1
        exact h1
      obtain ⟨u, -, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (matrixRowSum (digraphDistMatrix D))
      have hu_tr : 2 * digraphTransmission D u = n * (n - 1) := by
        have hr : (digraphTransmission D u : ℝ) = B := by
          rw [← matrixRowSum_digraphDistMatrix, ← hu_max, hsup_eq]
        have hr2 : 2 * (digraphTransmission D u : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          rw [hcast]
          dsimp [B] at hr
          linarith
        exact_mod_cast hr2
      obtain ⟨w, hw_lt⟩ := exists_lt_transmission_of_not_hamilton hloop hD hn hham hu_tr
      have hconst := (realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff
        (isIrreducible_digraphDistMatrix hloop hD)).mp (.inr (heq.trans hsup_eq.symm)) w u
      rw [matrixRowSum_digraphDistMatrix, matrixRowSum_digraphDistMatrix] at hconst
      have hw_eq_u : digraphTransmission D w = digraphTransmission D u := by exact_mod_cast hconst
      rw [hw_eq_u] at hw_lt
      exact (lt_irrefl _) (hw_lt.trans_eq hu_tr.symm)
  · rw [digraphDistSpectralRadius_eq_of_iso φ, (spectralRadii_directedCycle hn).2.2.1]

/-- Distance signless Laplacian spectral radius upper bound `q^D(D) ≤ n(n - 1)` for loopless
strongly connected finite digraphs on `n = Fintype.card V ≥ 2` vertices, with equality iff
`D ≅ C_n→`. -/
theorem digraph_distSignlessLapSpectralRadius_le_card_mul_sub_one {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hn : 2 ≤ Fintype.card V) :
    digraphDistSignlessLapSpectralRadius D ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
      (digraphDistSignlessLapSpectralRadius D =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V)))) := by
  let n := Fintype.card V
  let B : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hn1 : 1 ≤ n := by omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hcast : ((n * (n - 1) : ℕ) : ℝ) = B := by
    dsimp [B]
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hrow_le : ∀ u : V, matrixRowSum (digraphDistSignlessLapMatrix D) u ≤ B := fun u ↦ by
    rw [matrixRowSum_digraphDistSignlessLapMatrix, ← hcast]
    exact_mod_cast (transmission_bound_and_dipath hD hn1 u).1
  have hsup_le :
      Finset.univ.sup' Finset.univ_nonempty (matrixRowSum (digraphDistSignlessLapMatrix D)) ≤ B :=
    Finset.sup'_le _ _ fun u _ ↦ hrow_le u
  have hq_le : digraphDistSignlessLapSpectralRadius D ≤ B :=
    (realSpectralRadius_le_sup_matrixRowSum (digraphDistSignlessLapMatrix_nonneg D)).trans hsup_le
  refine ⟨hq_le, ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩⟩
  · by_cases hham : D.HasDirectedHamiltonCycle
    · obtain ⟨e, hge⟩ := exists_cycle_embedding_of_hamilton hham
      let D' := D.mapEquiv e.symm
      have hD'_loop : D'.IsLoopless := (D.isoMapEquiv e.symm).isLoopless_iff.mp hloop
      have hq_D' : digraphDistSignlessLapSpectralRadius D' =
          digraphDistSignlessLapSpectralRadius (Digraph.directedCycle n) := by
        rw [← digraphDistSignlessLapSpectralRadius_eq_of_iso (D.isoMapEquiv e.symm), heq,
          (spectralRadii_directedCycle hn).2.2.2]
      have hEq_D' : Digraph.directedCycle n = D' :=
        (digraphDistSignlessLapSpectralRadius_eq_iff_eq_of_le hD'_loop
          (isStronglyConnected_directedCycle hn1) hge).mp hq_D'
      exact ⟨(D.isoMapEquiv e.symm).trans (hEq_D' ▸ RelIso.refl _)⟩
    · exfalso
      have hsup_eq : Finset.univ.sup' Finset.univ_nonempty
          (matrixRowSum (digraphDistSignlessLapMatrix D)) = B := by
        refine le_antisymm hsup_le ?_
        have h1 := realSpectralRadius_le_sup_matrixRowSum (digraphDistSignlessLapMatrix_nonneg D)
        rw [← digraphDistSignlessLapSpectralRadius_def, heq] at h1
        exact h1
      obtain ⟨u, -, hu_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (matrixRowSum (digraphDistSignlessLapMatrix D))
      have hu_tr : 2 * digraphTransmission D u = n * (n - 1) := by
        have hr : 2 * (digraphTransmission D u : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          rw [← matrixRowSum_digraphDistSignlessLapMatrix, ← hu_max, hsup_eq, hcast]
        exact_mod_cast hr
      obtain ⟨w, hw_lt⟩ := exists_lt_transmission_of_not_hamilton hloop hD hn hham hu_tr
      have hconst := (realSpectralRadius_eq_inf_or_sup_matrixRowSum_iff
        (isIrreducible_digraphDistSignlessLapMatrix hloop hD)).mp (.inr (heq.trans hsup_eq.symm))
        w u
      rw [matrixRowSum_digraphDistSignlessLapMatrix,
        matrixRowSum_digraphDistSignlessLapMatrix] at hconst
      have hw_eq_u : digraphTransmission D w = digraphTransmission D u := by
        have : (digraphTransmission D w : ℝ) = (digraphTransmission D u : ℝ) := by linarith
        exact_mod_cast this
      rw [hw_eq_u] at hw_lt
      exact (lt_irrefl _) (hw_lt.trans_eq hu_tr.symm)
  · rw [digraphDistSignlessLapSpectralRadius_eq_of_iso φ, (spectralRadii_directedCycle hn).2.2.2]

/-- Combined directed-cycle extremal bounds and equality characterizations for a loopless strongly
connected finite digraph `D` on `n = Fintype.card V ≥ 2` vertices. -/
theorem digraph_cycle_bounds {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hD : D.IsStronglyConnected) (hn : 2 ≤ Fintype.card V) :
    (1 ≤ digraphAdjSpectralRadius D ∧
      (digraphAdjSpectralRadius D = 1 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V))))) ∧
    (2 ≤ digraphSignlessLapSpectralRadius D ∧
      (digraphSignlessLapSpectralRadius D = 2 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V))))) ∧
    (digraphDistSpectralRadius D ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ∧
      (digraphDistSpectralRadius D =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V))))) ∧
    (digraphDistSignlessLapSpectralRadius D ≤
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
      (digraphDistSignlessLapSpectralRadius D =
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ↔
        Nonempty (D.Iso (Digraph.directedCycle (Fintype.card V))))) :=
  ⟨one_le_digraph_adjSpectralRadius hD hn,
    two_le_digraph_signlessLapSpectralRadius hD hn,
    digraph_distSpectralRadius_le_card_mul_sub_one_div_two hloop hD hn,
    digraph_distSignlessLapSpectralRadius_le_card_mul_sub_one hloop hD hn⟩

end CompleteAndCycleBounds

end Papers.arxiv_1612_00648
