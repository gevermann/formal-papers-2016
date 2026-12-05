module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, Daniel Lokshtanov, "A
   $2\ell k$ Kernel for $\ell$-Component Order Connectivity", arXiv:1610.04711,
   https://arxiv.org/abs/1610.04711. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1610_04711.Defs
import Papers.arxiv_1610_04711.ReduciblePair
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Linear Programming Relaxation and Kernelization Lemmas

This module formalizes Section 5 (Lemmas 13–16) of Kumar and Lokshtanov,
*A $2\ell k$ Kernel for $\ell$-Component Order Connectivity* (`arXiv:1610.04711`):

- Existence of optimal solutions to the $\ell$-COC LP relaxation over every linearly ordered field
  `K` (`exists_lpOptimal`), derived via `Matrix.exists_isGreatest_of_bddAbove`.
- **Lemma 13**: `lpOptimal_restrict_erase` (and its multi-vertex version
  `lpOptimal_restrict_of_eq_one`).
- **Lemma 14**: `exists_eq_one_of_strictReduciblePair`.
- **Lemma 15**: `eq_one_and_zero_of_minimalReduciblePair`.
- **Lemma 16**: `ker_literal_counterexample` (showing that the literal algorithm
  requires removing components of size `≤ ℓ`), `exists_lpOptimal_eq_one_of_reduciblePair`, and
  `ker_step_sound_and_complete`.
-/

public section

namespace Papers.arxiv_1610_04711

section LPKernel

variable {V : Type*} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The all-ones assignment is always feasible for the $\ell$-COC LP relaxation. -/
theorem isLPFeasible_const_one (G : SimpleGraph V) (ℓ : ℕ) :
    IsLPFeasible G ℓ (fun _ : V => (1 : K)) := by
  rw [isLPFeasible_iff]
  refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun C hCcard _ => ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hCcard]
  push_cast
  have h0 : (0 : K) ≤ (ℓ : K) := Nat.cast_nonneg ℓ
  linarith

/-- The $\ell$-COC LP relaxation over any linearly ordered field `K` always admits an optimal
solution. -/
theorem exists_lpOptimal [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) :
    ∃ x : V → K, IsLPOptimal G ℓ x := by
  classical
  let ConnSub := {C : Finset V // C.card = ℓ + 1 ∧ IsConnectedSubset G C}
  let ι := (V ⊕ V) ⊕ ConnSub
  let A : Matrix ι V K := fun r v =>
    match r with
    | .inl (.inl u) => if u = v then (-1 : K) else 0
    | .inl (.inr u) => if u = v then (1 : K) else 0
    | .inr C => if v ∈ C.1 then (-1 : K) else 0
  let b : ι → K := fun r =>
    match r with
    | .inl (.inl _) => 0
    | .inl (.inr _) => 1
    | .inr _ => -1
  let c : V → K := fun _ => -1
  have hiff : ∀ x : V → K, A.mulVec x ≤ b ↔ IsLPFeasible G ℓ x := by
    intro x
    rw [isLPFeasible_iff]
    constructor
    · intro hle
      refine ⟨fun v => ⟨?_, ?_⟩, fun C hCcard hCconn => ?_⟩
      · have h := hle (.inl (.inl v))
        simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        linarith
      · have h := hle (.inl (.inr v))
        simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
        exact h
      · have h := hle (.inr ⟨C, hCcard, hCconn⟩)
        simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter] at h
        rw [Finset.sum_neg_distrib] at h
        linarith
    · rintro ⟨hbounds, hconn⟩ r
      rcases r with (u | u) | ⟨C, hCcard, hCconn⟩
      · simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [(hbounds u).1]
      · simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact (hbounds u).2
      · simp only [A, b, Matrix.mulVec, dotProduct, ite_mul, neg_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
        rw [Finset.sum_neg_distrib]
        linarith [hconn C hCcard hCconn]
  have hP : ∃ x : V → K, A.mulVec x ≤ b :=
    ⟨fun _ => 1, (hiff _).mpr (isLPFeasible_const_one G ℓ)⟩
  have hbdd : BddAbove ((dotProduct c ·) '' {x : V → K | A.mulVec x ≤ b}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hfeas := (hiff x).mp hx
    have hnonneg : (0 : K) ≤ ∑ v : V, x v :=
      Finset.sum_nonneg fun v _ => ((isLPFeasible_iff.mp hfeas).1 v).1
    have hdot : dotProduct c x = -(∑ v : V, x v) := by
      simp only [dotProduct, c, neg_mul, one_mul, Finset.sum_neg_distrib]
    dsimp only
    rw [hdot]
    linarith
  obtain ⟨x, hx, _, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove A b c hP hbdd
  refine ⟨x, isLPOptimal_iff.mpr ⟨(hiff x).mp hx, fun y hy => ?_⟩⟩
  have hle := hmax ⟨y, (hiff y).mpr hy, rfl⟩
  dsimp only at hle
  have hdotx : dotProduct c x = -(∑ v : V, x v) := by
    simp only [dotProduct, c, neg_mul, one_mul, Finset.sum_neg_distrib]
  have hdoty : dotProduct c y = -(∑ v : V, y v) := by
    simp only [dotProduct, c, neg_mul, one_mul, Finset.sum_neg_distrib]
  rw [hdotx, hdoty] at hle
  linarith

omit [IsStrictOrderedRing K] in
/-- Any two optimal LP solutions have the same objective value. -/
theorem lpOptimal_sum_eq [Fintype V] {G : SimpleGraph V} {ℓ : ℕ} {x y : V → K}
    (hx : IsLPOptimal G ℓ x) (hy : IsLPOptimal G ℓ y) :
    ∑ v : V, x v = ∑ v : V, y v :=
  le_antisymm ((isLPOptimal_iff.mp hx).2 y (isLPOptimal_iff.mp hy).1)
    ((isLPOptimal_iff.mp hy).2 x (isLPOptimal_iff.mp hx).1)

omit [IsStrictOrderedRing K] in
/-- Restricting an LP-feasible vector on `G` to any induced subgraph `G[s]` yields an LP-feasible
vector on `G[s]`. -/
theorem isLPFeasible_induce {G : SimpleGraph V} {ℓ : ℕ} {x : V → K}
    (hx : IsLPFeasible G ℓ x) (s : Set V) :
    IsLPFeasible (G.induce s) ℓ (fun u : s => x u.1) := by
  classical
  obtain ⟨hbounds, hconn⟩ := isLPFeasible_iff.mp hx
  rw [isLPFeasible_iff]
  refine ⟨fun u => hbounds u.1, fun C hCcard hCconn => ?_⟩
  let C₀ : Finset V := C.image Subtype.val
  have hC₀card : C₀.card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hCcard]
  have hC₀conn : IsConnectedSubset G C₀ := by
    rw [isConnectedSubset_iff] at hCconn ⊢
    have : Nonempty (C₀ : Set V) := (Finset.card_pos.mp (by omega : 0 < C₀.card)).coe_sort
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', ha', hav⟩ := Finset.mem_image.mp a.2
    obtain ⟨b', hb', hbv⟩ := Finset.mem_image.mp b.2
    let hom : ((G.induce s).induce (C : Set s)) →g (G.induce (C₀ : Set V)) :=
      ⟨fun u => ⟨u.1.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩, fun h => h⟩
    have hr := (hCconn.preconnected ⟨a', ha'⟩ ⟨b', hb'⟩).map hom
    rwa [show hom ⟨a', ha'⟩ = a from Subtype.ext hav,
      show hom ⟨b', hb'⟩ = b from Subtype.ext hbv] at hr
  have hsum := hconn C₀ hC₀card hC₀conn
  rwa [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at hsum

/-- Multi-vertex generalization of **Lemma 13**: if `x` is an optimal LP
solution on `G` and `x v = 1` for every `v ∈ S`, then restricting `x` to `G - S` yields an
optimal LP solution of value `(∑ v, x v) - |S|`. -/
theorem lpOptimal_restrict_of_eq_one [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ}
    {x : V → K} {S : Finset V} (hx : IsLPOptimal G ℓ x) (hS : ∀ v ∈ S, x v = 1) :
    IsLPOptimal (G.induce ({v : V | v ∉ S})) ℓ (fun u : {v : V | v ∉ S} => x u.1) ∧
    (∑ u : {v : V | v ∉ S}, x u.1) = (∑ v : V, x v) - (S.card : K) := by
  classical
  obtain ⟨hx_feas, hx_opt⟩ := isLPOptimal_iff.mp hx
  have hsplit : ∀ f : V → K,
      ∑ v : V, f v = (∑ u : {v : V | v ∉ S}, f u.1) + ∑ v ∈ S, f v := by
    intro f
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun v => v ∈ S) f
    have hSfilt : Finset.univ.filter (fun v => v ∈ S) = S := by ext v; simp
    rw [hSfilt] at h1
    have hcompl :
        ∑ u : {v : V | v ∉ S}, f u.1 = ∑ v ∈ Finset.univ.filter (fun v => v ∉ S), f v := by
      let e : {v : V | v ∉ S} ≃ Finset.univ.filter (fun v => v ∉ S) :=
        { toFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          invFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun v => v ∉ S)]
      exact Fintype.sum_equiv e (fun u => f u.1) (fun u => f u.1) fun _ => rfl
    rw [hcompl, add_comm]
    exact h1.symm
  have hsumS : ∑ v ∈ S, x v = (S.card : K) := by
    rw [Finset.sum_congr rfl fun v hv => hS v hv, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hval : (∑ u : {v : V | v ∉ S}, x u.1) = (∑ v : V, x v) - (S.card : K) := by
    have := hsplit x; rw [hsumS] at this; linarith
  refine ⟨isLPOptimal_iff.mpr ⟨isLPFeasible_induce hx_feas _, fun y hy => ?_⟩, hval⟩
  let z : V → K := fun v => if hv : v ∈ S then 1 else y ⟨v, hv⟩
  have hz_feas : IsLPFeasible G ℓ z := by
    obtain ⟨hy_bounds, hy_conn⟩ := isLPFeasible_iff.mp hy
    rw [isLPFeasible_iff]
    refine ⟨fun v => ?_, fun C hCcard hCconn => ?_⟩
    · dsimp only [z]; split_ifs with hv
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hy_bounds ⟨v, hv⟩
    · by_cases hCS : ∃ v ∈ C, v ∈ S
      · obtain ⟨v₀, hv₀C, hv₀S⟩ := hCS
        have hv₀_one : z v₀ = 1 := by dsimp only [z]; simp only [hv₀S, ↓reduceDIte]
        have hnonneg : ∀ v ∈ C, (0 : K) ≤ z v := fun v _ => by
          dsimp only [z]; split_ifs with hv
          · exact zero_le_one
          · exact (hy_bounds ⟨v, hv⟩).1
        calc (1 : K) = z v₀ := hv₀_one.symm
          _ ≤ ∑ v ∈ C, z v := Finset.single_le_sum hnonneg hv₀C
      · push Not at hCS
        let C' : Finset {v : V | v ∉ S} := C.attach.image fun u => ⟨u.1, hCS u.1 u.2⟩
        have hC'card : C'.card = ℓ + 1 := by
          rw [Finset.card_image_of_injective, Finset.card_attach, hCcard]
          intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
        have hC'conn : IsConnectedSubset (G.induce ({v : V | v ∉ S})) C' := by
          rw [isConnectedSubset_iff] at hCconn ⊢
          have : Nonempty (C' : Set {v : V | v ∉ S}) :=
            (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
          refine ⟨fun a b => ?_⟩
          obtain ⟨a₀, _, hav⟩ := Finset.mem_image.mp a.2
          obtain ⟨b₀, _, hbv⟩ := Finset.mem_image.mp b.2
          let hom : (G.induce (C : Set V)) →g
              ((G.induce ({v : V | v ∉ S})).induce (C' : Set {v : V | v ∉ S})) :=
            ⟨fun u => ⟨⟨u.1, hCS u.1 u.2⟩,
              Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩⟩, fun h => h⟩
          have hr := (hCconn.preconnected a₀ b₀).map hom
          rwa [show hom a₀ = a from Subtype.ext hav,
            show hom b₀ = b from Subtype.ext hbv] at hr
        have hsum := hy_conn C' hC'card hC'conn
        have hsum_eq : ∑ u ∈ C', y u = ∑ v ∈ C, z v := by
          rw [Finset.sum_image
            (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))]
          rw [← Finset.sum_attach C z]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [z]
          split_ifs with h
          · exact absurd h (hCS u.1 u.2)
          · rfl
        rwa [hsum_eq] at hsum
  have hopt_z := hx_opt z hz_feas
  have hz_split := hsplit z
  have hz_out : ∑ u : {v : V | v ∉ S}, z u.1 = ∑ u : {v : V | v ∉ S}, y u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [z]
    split_ifs with h
    · exact absurd h u.2
    · rfl
  have hz_in : ∑ v ∈ S, z v = (S.card : K) := by
    have : ∀ v ∈ S, z v = 1 := fun v hv => by
      dsimp only [z]
      simp only [hv, ↓reduceDIte]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hz_out, hz_in] at hz_split
  linarith

/-- **Lemma 13 (`\label{helper}`, `main.tex:340-345`)**: If `x` is an optimal LP solution for `G`
with `x v = 1`, then restricting `x` to `G - v` is an optimal LP solution of value
`(∑ u, x u) - 1`. -/
theorem lpOptimal_restrict_erase [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ}
    {x : V → K} {v : V} (hx : IsLPOptimal G ℓ x) (hv : x v = 1) :
    IsLPOptimal (G.induce ({u : V | u ≠ v})) ℓ (fun u : {u : V | u ≠ v} => x u.1) ∧
    (∑ u : {u : V | u ≠ v}, x u.1) = (∑ u : V, x u) - 1 := by
  classical
  obtain ⟨hoptS, hvalS⟩ := lpOptimal_restrict_of_eq_one (S := {v}) hx (fun u hu => by
    rw [Finset.mem_singleton.mp hu]; exact hv)
  rw [Finset.card_singleton, Nat.cast_one] at hvalS
  let e : {u : V | u ≠ v} ≃ {u : V | u ∉ ({v} : Finset V)} :=
    { toFun := fun u => ⟨u.1, Finset.notMem_singleton.mpr u.2⟩
      invFun := fun u => ⟨u.1, Finset.notMem_singleton.mp u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_eq : ∑ u : {u : V | u ≠ v}, x u.1 = ∑ u : {u : V | u ∉ ({v} : Finset V)}, x u.1 :=
    Fintype.sum_equiv e (fun u => x u.1) (fun u => x u.1) fun _ => rfl
  refine ⟨isLPOptimal_iff.mpr ⟨isLPFeasible_induce (isLPOptimal_iff.mp hx).1 _, fun y hy => ?_⟩,
    hsum_eq.trans hvalS⟩
  have hy' :
      IsLPFeasible (G.induce ({u : V | u ∉ ({v} : Finset V)})) ℓ (fun u => y (e.symm u)) := by
    obtain ⟨hyb, hyc⟩ := isLPFeasible_iff.mp hy
    refine isLPFeasible_iff.mpr ⟨fun u => hyb (e.symm u), fun C hCcard hCconn => ?_⟩
    let C' : Finset {u : V | u ≠ v} := C.image e.symm
    have hC'card : C'.card = ℓ + 1 := by
      rw [Finset.card_image_of_injective _ e.symm.injective, hCcard]
    have hC'conn : IsConnectedSubset (G.induce ({u : V | u ≠ v})) C' := by
      rw [isConnectedSubset_iff] at hCconn ⊢
      have : Nonempty (C' : Set {u : V | u ≠ v}) :=
        (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
      refine ⟨fun a b => ?_⟩
      obtain ⟨a₀, ha₀, hav⟩ := Finset.mem_image.mp a.2
      obtain ⟨b₀, hb₀, hbv⟩ := Finset.mem_image.mp b.2
      let hom : ((G.induce ({u : V | u ∉ ({v} : Finset V)})).induce (C : Set _)) →g
          ((G.induce ({u : V | u ≠ v})).induce (C' : Set _)) :=
        ⟨fun u => ⟨e.symm u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩, fun h => h⟩
      have hr := (hCconn.preconnected ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩).map hom
      rwa [show hom ⟨a₀, ha₀⟩ = a from Subtype.ext hav,
        show hom ⟨b₀, hb₀⟩ = b from Subtype.ext hbv] at hr
    have hsum := hyc C' hC'card hC'conn
    rwa [Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)] at hsum
  rw [hsum_eq]
  have hopt := (isLPOptimal_iff.mp hoptS).2 (fun u => y (e.symm u)) hy'
  rwa [Fintype.sum_equiv e.symm (fun u => y (e.symm u)) y fun _ => rfl] at hopt

/-- Setting `X = 1` and `Y = 0` in any LP-feasible solution preserves LP feasibility whenever
`openNbrs G Y ⊆ X` and every component of `G[Y]` has size `≤ ℓ`. -/
theorem isLPFeasible_set_one_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ}
    {X Y : Finset V} (hYclosed : openNbrs G Y ⊆ X)
    (hYcomp_le : ∀ c : (G.induce (Y : Set V)).ConnectedComponent, componentWeight G Y c ≤ ℓ)
    {x : V → K} (hx : IsLPFeasible G ℓ x) :
    IsLPFeasible G ℓ (fun v => if v ∈ X then 1 else if v ∈ Y then 0 else x v) := by
  obtain ⟨hbounds, hconn⟩ := isLPFeasible_iff.mp hx
  rw [isLPFeasible_iff]
  let x' : V → K := fun v => if v ∈ X then 1 else if v ∈ Y then 0 else x v
  have hx'_bounds : ∀ v, 0 ≤ x' v ∧ x' v ≤ 1 := fun v => by
    dsimp only [x']
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hbounds v
  refine ⟨hx'_bounds, fun C hCcard hCconn => ?_⟩
  by_cases hCX : ∃ u ∈ C, u ∈ X
  · obtain ⟨u, huC, huX⟩ := hCX
    have hu_one : x' u = 1 := by simp only [x', huX, ↓reduceIte]
    calc (1 : K) = x' u := hu_one.symm
      _ ≤ ∑ v ∈ C, x' v := Finset.single_le_sum (fun v _ => (hx'_bounds v).1) huC
  · have hCY : ¬ ∃ y ∈ C, y ∈ Y := fun h =>
      hCX (connectedSubset_intersects_left hYclosed hYcomp_le hCcard hCconn h)
    have heq : ∑ v ∈ C, x' v = ∑ v ∈ C, x v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvX : v ∉ X := fun h => hCX ⟨v, hv, h⟩
      have hvY : v ∉ Y := fun h => hCY ⟨v, hv, h⟩
      simp only [x', hvX, hvY, ↓reduceIte]
    rw [heq]
    exact hconn C hCcard hCconn

/-- For any reducible pair `(X, Y)` (`ℓ ≥ 1`) and any optimal LP solution `x`, the sum of `x` on
`X ∪ Y` equals `|X|`, and every pairwise-disjoint family of `|X|` connected subsets of `X ∪ Y` of
size `≥ ℓ + 1` satisfies `∑_{v ∈ C_u} x_v = 1` for every `u ∈ X`. -/
theorem sum_eq_card_of_lpOptimal_reduciblePair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y)
    {x : V → K} (hx : IsLPOptimal G ℓ x) :
    (∑ v ∈ X ∪ Y, x v = (X.card : K)) ∧
    ∀ (C : X → Finset V),
      (Pairwise fun u₁ u₂ => Disjoint (C u₁) (C u₂)) →
      (∀ u, C u ⊆ X ∪ Y ∧ IsConnectedSubset G (C u) ∧ ℓ + 1 ≤ (C u).card) →
      ∀ u, ∑ v ∈ C u, x v = 1 := by
  classical
  obtain ⟨hx_feas, hx_opt⟩ := isLPOptimal_iff.mp hx
  obtain ⟨hx_bounds, hx_conn⟩ := isLPFeasible_iff.mp hx_feas
  obtain ⟨-, hXYdisj, hYclosed, hYcomp_le, -⟩ := isReduciblePair_iff.mp hred
  let x' : V → K := fun v => if v ∈ X then 1 else if v ∈ Y then 0 else x v
  have hx'_feas : IsLPFeasible G ℓ x' :=
    isLPFeasible_set_one_zero hYclosed hYcomp_le hx_feas
  have hsum_le : ∑ v ∈ X ∪ Y, x v ≤ (X.card : K) := by
    have hopt := hx_opt x' hx'_feas
    have hsplit_x : ∑ v : V, x v = (∑ v ∈ X ∪ Y, x v) + ∑ v ∈ Finset.univ \ (X ∪ Y), x v :=
      (Finset.sum_add_sum_compl (X ∪ Y) x).symm
    have hsplit_x' : ∑ v : V, x' v = (∑ v ∈ X ∪ Y, x' v) + ∑ v ∈ Finset.univ \ (X ∪ Y), x' v :=
      (Finset.sum_add_sum_compl (X ∪ Y) x').symm
    have hcompl_eq : ∑ v ∈ Finset.univ \ (X ∪ Y), x' v = ∑ v ∈ Finset.univ \ (X ∪ Y), x v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hnot := (Finset.mem_sdiff.mp hv).2
      have hvX : v ∉ X := fun h => hnot (Finset.mem_union_left _ h)
      have hvY : v ∉ Y := fun h => hnot (Finset.mem_union_right _ h)
      simp only [x', hvX, hvY, ↓reduceIte]
    have hXY_eq : ∑ v ∈ X ∪ Y, x' v = (X.card : K) := by
      rw [Finset.sum_union hXYdisj]
      have h1 : ∑ v ∈ X, x' v = (X.card : K) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : K))
            fun v hv => by simp only [x', hv, ↓reduceIte],
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ v ∈ Y, x' v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvX : v ∉ X := Finset.disjoint_right.mp hXYdisj hv
        simp only [x', hvX, hv, ↓reduceIte]
      rw [h1, h2, add_zero]
    rw [hsplit_x, hsplit_x', hcompl_eq, hXY_eq] at hopt
    linarith
  have hpack_bound : ∀ (C : X → Finset V),
      (Pairwise fun u₁ u₂ => Disjoint (C u₁) (C u₂)) →
      (∀ u, C u ⊆ X ∪ Y ∧ IsConnectedSubset G (C u) ∧ ℓ + 1 ≤ (C u).card) →
      (∀ u, (1 : K) ≤ ∑ v ∈ C u, x v) ∧
      (X.card : K) ≤ ∑ u : X, ∑ v ∈ C u, x v ∧
      ∑ u : X, ∑ v ∈ C u, x v ≤ ∑ v ∈ X ∪ Y, x v := by
    intro C hdisj hprops
    have hge1 : ∀ u : X, (1 : K) ≤ ∑ v ∈ C u, x v := fun u => by
      obtain ⟨_, hconn, hcard⟩ := hprops u
      obtain ⟨K₀, hKsub, hKcard, hKconn⟩ := exists_connectedSubset_card_eq hconn (by omega) hcard
      calc (1 : K) ≤ ∑ v ∈ K₀, x v := hx_conn K₀ hKcard hKconn
        _ ≤ ∑ v ∈ C u, x v := Finset.sum_le_sum_of_subset_of_nonneg hKsub
            fun v _ _ => (hx_bounds v).1
    have hsum_ge : (X.card : K) ≤ ∑ u : X, ∑ v ∈ C u, x v := by
      calc (X.card : K) = ∑ _u : X, (1 : K) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
        _ ≤ ∑ u : X, ∑ v ∈ C u, x v := Finset.sum_le_sum fun u _ => hge1 u
    have hsum_le_XY : ∑ u : X, ∑ v ∈ C u, x v ≤ ∑ v ∈ X ∪ Y, x v := by
      have hpw : Set.PairwiseDisjoint (Finset.univ : Finset X) C :=
        fun u₁ _ u₂ _ hne => hdisj hne
      rw [← Finset.sum_biUnion hpw]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => (hx_bounds v).1
      intro v hv
      obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp hv
      exact (hprops u).1 hvu
    exact ⟨hge1, hsum_ge, hsum_le_XY⟩
  -- Apply to the packing from Lemma 11 to pin down `∑ v ∈ X ∪ Y, x v = X.card`
  obtain ⟨assigned, hass_disj, _, hCu_props⟩ := reduciblePair_connected_packing hℓ hred
  let C₀ : X → Finset V := fun u => insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
  have hC₀_disj : Pairwise fun u₁ u₂ : X => Disjoint (C₀ u₁) (C₀ u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · exact hne (Subtype.ext h)
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h2'
        exact Finset.disjoint_left.mp hXYdisj u₁.2 (compVertices_subset c hvc)
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h1'
        exact Finset.disjoint_left.mp hXYdisj u₂.2 (h ▸ compVertices_subset c hvc)
      · obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp h1'
        obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp h2'
        have hceq : c₁ = c₂ := by
          by_contra hcne
          exact Finset.disjoint_left.mp (compVertices_pairwise_disjoint G (Y : Set V) hcne)
            hvc₁ hvc₂
        subst hceq
        exact Finset.disjoint_left.mp (hass_disj hne) hc₁ hc₂
  obtain ⟨_, hge_card, hle_XY⟩ := hpack_bound C₀ hC₀_disj hCu_props
  have hsum_eq : ∑ v ∈ X ∪ Y, x v = (X.card : K) := le_antisymm hsum_le (hge_card.trans hle_XY)
  refine ⟨hsum_eq, fun C hdisj hprops u => ?_⟩
  obtain ⟨hge1, _, hle_XY'⟩ := hpack_bound C hdisj hprops
  rw [hsum_eq] at hle_XY'
  have hsum_one : ∑ u' : X, ∑ v ∈ C u', x v = ∑ _u' : X, (1 : K) := by
    have hcard_eq : (X.card : K) = ∑ _u' : X, (1 : K) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    exact le_antisymm (hcard_eq ▸ hle_XY') (Finset.sum_le_sum fun u' _ => hge1 u')
  have hdiff_zero : ∑ u' : X, ((∑ v ∈ C u', x v) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_one, sub_self]
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ =>
    sub_nonneg.mpr (hge1 u')).mp hdiff_zero u (Finset.mem_univ u)
  linarith

/-- **Lemma 14 (`\label{strictx}`, `main.tex:348-354`)**: If `(X, Y)` is a strict reducible pair
(`ℓ ≥ 1`), then every optimal LP solution sets `x u = 1` for at least one vertex `u ∈ X`. -/
theorem exists_eq_one_of_strictReduciblePair [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hstrict : IsStrictReduciblePair G ℓ X Y)
    {x : V → K} (hx : IsLPOptimal G ℓ x) :
    ∃ u ∈ X, x u = 1 := by
  classical
  have hred : IsReduciblePair G ℓ X Y := hstrict.isReduciblePair
  obtain ⟨-, hXYdisj, -, hYcomp_le, -⟩ := isReduciblePair_iff.mp hred
  obtain ⟨hx_bounds, hx_conn⟩ := isLPFeasible_iff.mp (isLPOptimal_iff.mp hx).1
  obtain ⟨assigned, u_j, hass_disj, hass_adj, hCu_props, huj_card⟩ :=
    strictReduciblePair_connected_packing hℓ hstrict
  let C : X → Finset V := fun u => insert u.1 ((assigned u).biUnion (compVertices G (Y : Set V)))
  have hC_disj : Pairwise fun u₁ u₂ : X => Disjoint (C u₁) (C u₂) := by
    intro u₁ u₂ hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · exact hne (Subtype.ext h)
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h2'
        exact Finset.disjoint_left.mp hXYdisj u₁.2 (compVertices_subset c hvc)
    · rcases Finset.mem_insert.mp h2 with h | h2'
      · obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h1'
        exact Finset.disjoint_left.mp hXYdisj u₂.2 (h ▸ compVertices_subset c hvc)
      · obtain ⟨c₁, hc₁, hvc₁⟩ := Finset.mem_biUnion.mp h1'
        obtain ⟨c₂, hc₂, hvc₂⟩ := Finset.mem_biUnion.mp h2'
        have hceq : c₁ = c₂ := by
          by_contra hcne
          exact Finset.disjoint_left.mp (compVertices_pairwise_disjoint G (Y : Set V) hcne)
            hvc₁ hvc₂
        subst hceq
        exact Finset.disjoint_left.mp (hass_disj hne) hc₁ hc₂
  have hsum_uj : ∑ v ∈ C u_j, x v = 1 :=
    (sum_eq_card_of_lpOptimal_reduciblePair hℓ hred hx).2 C hC_disj hCu_props u_j
  refine ⟨u_j.1, u_j.2, ?_⟩
  by_contra hne1
  have hlt1 : x u_j.1 < 1 := lt_of_le_of_ne (hx_bounds u_j.1).2 hne1
  -- There exists `w ∈ C u_j \ {u_j}` with `0 < x w`.
  have hex_pos : ∃ w ∈ (assigned u_j).biUnion (compVertices G (Y : Set V)), 0 < x w := by
    by_contra hall
    push Not at hall
    have hnotmem : u_j.1 ∉ (assigned u_j).biUnion (compVertices G (Y : Set V)) := fun h => by
      obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp h
      exact Finset.disjoint_left.mp hXYdisj u_j.2 (compVertices_subset c hvc)
    have hzero : ∑ v ∈ (assigned u_j).biUnion (compVertices G (Y : Set V)), x v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (hall v hv) (hx_bounds v).1
    have : ∑ v ∈ C u_j, x v = x u_j.1 := by
      dsimp only [C]
      rw [Finset.sum_insert hnotmem, hzero, add_zero]
    linarith
  obtain ⟨w, hw_bi, hxw_pos⟩ := hex_pos
  obtain ⟨c, hc_ass, hwc⟩ := Finset.mem_biUnion.mp hw_bi
  let D : Finset V := insert u_j.1 (((assigned u_j).erase c).biUnion (compVertices G (Y : Set V)))
  have hD_conn : IsConnectedSubset G D :=
    starComp_connected u_j ((assigned u_j).erase c) fun c' hc' =>
      hass_adj u_j c' (Finset.mem_of_mem_erase hc')
  have hD_sub : D ⊆ (C u_j).erase w := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hvw
      subst hvw
      rcases Finset.mem_insert.mp hv with heq | hv'
      · exact Finset.disjoint_left.mp hXYdisj (heq ▸ u_j.2) (compVertices_subset c hwc)
      · obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.mp hv'
        have hcne : c' ≠ c := (Finset.mem_erase.mp hc').1
        exact Finset.disjoint_left.mp (compVertices_pairwise_disjoint G (Y : Set V) hcne) hvc' hwc
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_insert_self _ _
      · obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.mp hv'
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨c', Finset.mem_of_mem_erase hc', hvc'⟩)
  have hC_sub_union : C u_j ⊆ D ∪ compVertices G (Y : Set V) c := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · obtain ⟨c', hc', hvc'⟩ := Finset.mem_biUnion.mp hv'
      by_cases hceq : c' = c
      · exact Finset.mem_union_right _ (hceq ▸ hvc')
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨c', Finset.mem_erase.mpr ⟨hceq, hc'⟩, hvc'⟩))
  have hD_card : ℓ + 1 ≤ D.card := by
    have h1 := Finset.card_le_card hC_sub_union
    dsimp only [C] at h1
    have h2 := Finset.card_union_le D (compVertices G (Y : Set V) c)
    have h3 : (compVertices G (Y : Set V) c).card ≤ ℓ := by
      rw [compVertices_card_eq_ncard, ← componentWeight_eq]; exact hYcomp_le c
    omega
  obtain ⟨K₀, hKsub, hKcard, hKconn⟩ := exists_connectedSubset_card_eq hD_conn (by omega) hD_card
  have hKsum := hx_conn K₀ hKcard hKconn
  have hwC : w ∈ C u_j := Finset.mem_insert_of_mem hw_bi
  have hsum_erase : ∑ v ∈ (C u_j).erase w, x v = (∑ v ∈ C u_j, x v) - x w := by
    have := Finset.add_sum_erase (C u_j) x hwC
    linarith
  have hKle : ∑ v ∈ K₀, x v ≤ ∑ v ∈ (C u_j).erase w, x v :=
    Finset.sum_le_sum_of_subset_of_nonneg (hKsub.trans hD_sub) fun v _ _ => (hx_bounds v).1
  linarith

/-- **Lemma 15 (`\label{redpair}`, `main.tex:356-362`)**: If `(X, Y)` is a minimal reducible pair
(`ℓ ≥ 1`) and an optimal LP solution `x` sets `x v = 1` for at least one `v ∈ X`, then `x u = 1`
for all `u ∈ X` and `x w = 0` for all `w ∈ Y`. -/
theorem eq_one_and_zero_of_minimalReduciblePair [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hmin : IsMinimalReduciblePair G ℓ X Y)
    {x : V → K} (hx : IsLPOptimal G ℓ x) (hv : ∃ v ∈ X, x v = 1) :
    (∀ u ∈ X, x u = 1) ∧ (∀ w ∈ Y, x w = 0) := by
  classical
  obtain ⟨hred, hminim⟩ := isMinimalReduciblePair_iff.mp hmin
  obtain ⟨hXne, hXYdisj, hYclosed, hYcomp_le, f, hf⟩ := isReduciblePair_iff.mp hred
  obtain ⟨hf_edge, hf_cap, hf_dem⟩ := isWeightedQExpansion_iff.mp hf
  have := Fintype.ofFinite (G.induce (Y : Set V)).ConnectedComponent
  -- Step 1: Show `∀ u ∈ X, x u = 1`.
  have hX_one : ∀ u ∈ X, x u = 1 := by
    let X' : Finset V := X.filter fun u => x u = 1
    have hX'sub : X' ⊆ X := Finset.filter_subset _ _
    have hX'ne : X'.Nonempty := by
      obtain ⟨v, hvX, hv1⟩ := hv
      exact ⟨v, Finset.mem_filter.mpr ⟨hvX, hv1⟩⟩
    by_contra hnotall
    push Not at hnotall
    have hX'ssub : X' ⊂ X := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hX'sub, fun heq => ?_⟩
      obtain ⟨u, huX, hu1⟩ := hnotall
      have huX' : u ∈ X' := heq.symm ▸ huX
      exact hu1 (Finset.mem_filter.mp huX').2
    -- Components of `G[Y]` whose neighbors in `X` all lie in `X'`.
    let Y' : Finset (G.induce (Y : Set V)).ConnectedComponent :=
      Finset.univ.filter fun c =>
        ∀ u : X, (componentQuotientGraph G X Y).Adj (.inl u) (.inr c) → u.1 ∈ X'
    let Z : Finset V := Y'.biUnion (compVertices G (Y : Set V))
    -- Claim: some `u' ∈ X'` sends positive `f`-weight to some `c* ∉ Y'`.
    have hex_cross : ∃ (u' : X) (c_star : (G.induce (Y : Set V)).ConnectedComponent),
        u'.1 ∈ X' ∧ c_star ∉ Y' ∧ 1 ≤ f u' c_star := by
      by_contra hno
      push Not at hno
      have hzero_cross : ∀ (u' : X) (c : (G.induce (Y : Set V)).ConnectedComponent),
          u'.1 ∈ X' → c ∉ Y' → f u' c = 0 := fun u' c hu' hc => by
        have := hno u' c hu' hc; omega
      -- Then `(X', Z)` would be a reducible pair with `X' ⊂ X` and `Z ⊆ Y`.
      have hZY : Z ⊆ Y := fun v hv => by
        obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv; exact compVertices_subset c hvc
      have hZclosed : openNbrs G Z ⊆ X' := by
        intro w hw
        obtain ⟨hwnotZ, y, hyZ, hadj⟩ := mem_openNbrs.mp hw
        obtain ⟨c, hcY', hyc⟩ := Finset.mem_biUnion.mp hyZ
        have hwnotY : w ∉ Y := fun hwY => by
          obtain ⟨hyY, hcy⟩ := mem_compVertices.mp hyc
          have hcw : (G.induce (Y : Set V)).connectedComponentMk ⟨w, hwY⟩ = c :=
            (SimpleGraph.ConnectedComponent.sound (show (G.induce (Y : Set V)).Adj ⟨y, hyY⟩ ⟨w, hwY⟩
              from hadj).reachable).symm.trans hcy
          exact hwnotZ (Finset.mem_biUnion.mpr ⟨c, hcY', mem_compVertices.mpr ⟨hwY, hcw⟩⟩)
        have hwX : w ∈ X := hYclosed (mem_openNbrs.mpr ⟨hwnotY, y, compVertices_subset c hyc, hadj⟩)
        obtain ⟨hyY, hcy⟩ := mem_compVertices.mp hyc
        exact (Finset.mem_filter.mp hcY').2 ⟨w, hwX⟩ ⟨⟨y, hyY⟩, hcy, hadj.symm⟩
      obtain ⟨eZ, heZ⟩ := compUnion_equiv G Y Y'
      have := Fintype.ofFinite (G.induce (Z : Set V)).ConnectedComponent
      have hX'Z_red : IsReduciblePair G ℓ X' Z := by
        refine isReduciblePair_iff.mpr ⟨hX'ne, Disjoint.mono hX'sub hZY hXYdisj, hZclosed, ?_, ?_⟩
        · intro cZ
          rw [componentWeight_eq, ← compVertices_card_eq_ncard, ← eZ.apply_symm_apply cZ, heZ,
            compVertices_card_eq_ncard, ← componentWeight_eq]
          exact hYcomp_le (eZ.symm cZ).1
        · let f' : X' → (G.induce (Z : Set V)).ConnectedComponent → ℕ :=
            fun u cZ => f ⟨u.1, hX'sub u.2⟩ (eZ.symm cZ).1
          refine ⟨f', isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩⟩
          · rw [isEdgeWeight_iff]
            intro u cZ hna
            refine isEdgeWeight_iff.mp hf_edge ⟨u.1, hX'sub u.2⟩ (eZ.symm cZ).1
              fun ⟨y, hcy, hadjG⟩ => hna ?_
            have hyZ := (heZ (eZ.symm cZ)).symm ▸ mem_compVertices.mpr ⟨y.2, hcy⟩
            rw [eZ.apply_symm_apply] at hyZ
            obtain ⟨hyZ_mem, hcyZ⟩ := mem_compVertices.mp hyZ
            exact ⟨⟨y.1, hyZ_mem⟩, hcyZ, hadjG⟩
          · rw [satisfiesCapacity_iff]
            intro cZ
            have hwt : componentWeight G Z cZ = componentWeight G Y (eZ.symm cZ).1 := by
              rw [componentWeight_eq, componentWeight_eq, ← compVertices_card_eq_ncard,
                ← compVertices_card_eq_ncard, ← eZ.apply_symm_apply cZ, heZ, Equiv.symm_apply_apply]
            rw [hwt]
            let emb : X' ↪ X := ⟨fun u => ⟨u.1, hX'sub u.2⟩,
              fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
            have hle : ∑ u : X', f' u cZ ≤ ∑ u : X, f u (eZ.symm cZ).1 := by
              have hmap := Finset.sum_map Finset.univ emb (fun u => f u (eZ.symm cZ).1)
              have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
              calc ∑ u : X', f' u cZ = ∑ u ∈ Finset.univ.map emb, f u (eZ.symm cZ).1 := hmap.symm
                _ ≤ ∑ u : X, f u (eZ.symm cZ).1 :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
            exact hle.trans (satisfiesCapacity_iff.mp hf_cap (eZ.symm cZ).1)
          · rw [satisfiesDemand_iff]
            intro u
            rw [Fintype.sum_equiv eZ.symm (fun cZ => f' u cZ)
              (fun c => f ⟨u.1, hX'sub u.2⟩ c.1) fun _ => rfl]
            rw [Finset.sum_coe_sort Y' (fun c => f ⟨u.1, hX'sub u.2⟩ c)]
            have heq : ∑ c ∈ Y', f ⟨u.1, hX'sub u.2⟩ c =
                ∑ c : (G.induce (Y : Set V)).ConnectedComponent, f ⟨u.1, hX'sub u.2⟩ c := by
              refine Finset.sum_subset (Finset.subset_univ Y') fun c _ hc => ?_
              exact hzero_cross ⟨u.1, hX'sub u.2⟩ c u.2 hc
            rw [heq]
            exact satisfiesDemand_iff.mp hf_dem ⟨u.1, hX'sub u.2⟩
      exact hminim ⟨X', Z, hX'Z_red, hX'ssub, hZY⟩
    obtain ⟨u', c_star, hu'X', hc_star_not, hfu'_pos⟩ := hex_cross
    -- Since `c_star ∉ Y'`, some `u_star ∈ X \ X'` is adjacent to `c_star`.
    have hex_ustar : ∃ u_star : X, u_star.1 ∉ X' ∧
        (componentQuotientGraph G X Y).Adj (.inl u_star) (.inr c_star) := by
      have hnot := (Finset.mem_filter.not.mp hc_star_not)
      simp only [Finset.mem_univ, true_and, not_forall] at hnot
      obtain ⟨u_star, hadj, hnotX'⟩ := hnot
      exact ⟨u_star, hnotX', hadj⟩
    obtain ⟨u_star, hu_star_not, hadj_star⟩ := hex_ustar
    -- Work in `G₁ = G - X'` with `X₁ = X \ X'` and `Y₁ = Y \ Z`.
    let V₁ : Set V := {v : V | v ∉ X'}
    let G₁ : SimpleGraph V₁ := G.induce V₁
    let Y_rem : Finset (G.induce (Y : Set V)).ConnectedComponent := Finset.univ \ Y'
    let X_rem : Finset V := X \ X'
    let Y_remV : Finset V := Y_rem.biUnion (compVertices G (Y : Set V))
    have hXrem_out : ∀ v ∈ X_rem, v ∈ V₁ := fun v hv => (Finset.mem_sdiff.mp hv).2
    have hYrem_subY : Y_remV ⊆ Y := fun v hv => by
      obtain ⟨c, -, hvc⟩ := Finset.mem_biUnion.mp hv; exact compVertices_subset c hvc
    have hYrem_out : ∀ v ∈ Y_remV, v ∈ V₁ := fun v hv =>
      Finset.disjoint_right.mp (Disjoint.mono_left hX'sub hXYdisj) (hYrem_subY hv)
    let X₁ : Finset V₁ := X_rem.attach.image fun u => ⟨u.1, hXrem_out u.1 u.2⟩
    let Y₁ : Finset V₁ := Y_remV.attach.image fun u => ⟨u.1, hYrem_out u.1 u.2⟩
    -- Build equivalences `eX₁ : X_rem ≃ X₁` and `eY₁ : Y_rem ≃ cc(G₁[Y₁])`.
    have hX₁_mem : ∀ u : V₁, u ∈ X₁ ↔ u.1 ∈ X_rem := fun u => by
      simp only [X₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, heq⟩ => by cases congrArg Subtype.val heq; exact ha,
        fun hu => ⟨u.1, hu, Subtype.ext rfl⟩⟩
    have hY₁_mem : ∀ u : V₁, u ∈ Y₁ ↔ u.1 ∈ Y_remV := fun u => by
      simp only [Y₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨a, ha, heq⟩ => by cases congrArg Subtype.val heq; exact ha,
        fun hu => ⟨u.1, hu, Subtype.ext rfl⟩⟩
    let eX₁ : X₁ ≃ X_rem :=
      { toFun := fun u => ⟨u.1.1, (hX₁_mem u.1).mp u.2⟩
        invFun := fun u => ⟨⟨u.1, hXrem_out u.1 u.2⟩, (hX₁_mem _).mpr u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    -- Isomorphism `G₁[Y₁] ≃g G[Y_remV]`, combined with `compUnion_equiv G Y Y_rem`.
    obtain ⟨eY_rem, heY_rem⟩ := compUnion_equiv G Y Y_rem
    let isoY : (G₁.induce (Y₁ : Set V₁)) ≃g (G.induce (Y_remV : Set V)) :=
      { toFun := fun u => ⟨u.1.1, (hY₁_mem u.1).mp u.2⟩
        invFun := fun u => ⟨⟨u.1, hYrem_out u.1 u.2⟩, (hY₁_mem _).mpr u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    let eCompIso : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent ≃
        (G.induce (Y_remV : Set V)).ConnectedComponent :=
      { toFun := SimpleGraph.ConnectedComponent.map isoY.toHom
        invFun := SimpleGraph.ConnectedComponent.map isoY.symm.toHom
        left_inv := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h u => simp [SimpleGraph.ConnectedComponent.map_mk]
        right_inv := fun c => by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h u => simp [SimpleGraph.ConnectedComponent.map_mk] }
    let eY₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent ≃ Y_rem :=
      eCompIso.trans eY_rem.symm
    have heY₁_mem : ∀ (c₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent) (y : V₁),
        y ∈ compVertices G₁ (Y₁ : Set V₁) c₁ ↔ y.1 ∈ compVertices G (Y : Set V) (eY₁ c₁).1 := by
      intro c₁ y
      rw [mem_compVertices, ← heY_rem (eY₁ c₁)]
      dsimp only [eY₁, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rw [mem_compVertices]
      constructor
      · rintro ⟨hyY₁, hcy⟩
        refine ⟨(hY₁_mem y).mp hyY₁, ?_⟩
        have hmap := congrArg (SimpleGraph.ConnectedComponent.map isoY.toHom) hcy
        simpa [eCompIso, isoY, SimpleGraph.ConnectedComponent.map_mk] using hmap
      · rintro ⟨hyYrem, hcy⟩
        refine ⟨(hY₁_mem y).mpr hyYrem, ?_⟩
        have hmap := congrArg (SimpleGraph.ConnectedComponent.map isoY.symm.toHom) hcy
        rw [SimpleGraph.ConnectedComponent.map_mk] at hmap
        have hleft : eCompIso.symm (eCompIso c₁) = c₁ := eCompIso.symm_apply_apply c₁
        exact hmap.trans hleft
    have heY₁_wt : ∀ c₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent,
        componentWeight G₁ Y₁ c₁ = componentWeight G Y (eY₁ c₁).1 := by
      intro c₁
      rw [componentWeight_eq, componentWeight_eq, ← compVertices_card_eq_ncard,
        ← compVertices_card_eq_ncard]
      refine Finset.card_bij (fun y _ => y.1) (fun y hy => (heY₁_mem c₁ y).mp hy)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ?_)
      have hvrem : v ∈ Y_remV := Finset.mem_biUnion.mpr ⟨(eY₁ c₁).1, (eY₁ c₁).2, hv⟩
      exact ⟨⟨v, hYrem_out v hvrem⟩, (heY₁_mem c₁ ⟨v, hYrem_out v hvrem⟩).mpr hv, rfl⟩
    -- Prove `IsStrictReduciblePair G₁ ℓ X₁ Y₁`.
    have hX₁_ne : X₁.Nonempty :=
      ⟨⟨u_star.1, hu_star_not⟩, (hX₁_mem _).mpr (Finset.mem_sdiff.mpr ⟨u_star.2, hu_star_not⟩)⟩
    have hX₁Y₁_disj : Disjoint X₁ Y₁ := by
      rw [Finset.disjoint_left]
      intro u huX₁ huY₁
      exact Finset.disjoint_left.mp hXYdisj
        (Finset.mem_sdiff.mp ((hX₁_mem u).mp huX₁)).1 (hYrem_subY ((hY₁_mem u).mp huY₁))
    have hY₁_closed : openNbrs G₁ Y₁ ⊆ X₁ := by
      intro w hw
      obtain ⟨hwnotY₁, y, hyY₁, hadj⟩ := mem_openNbrs.mp hw
      have hyrem : y.1 ∈ Y_remV := (hY₁_mem y).mp hyY₁
      obtain ⟨c, hcYrem, hyc⟩ := Finset.mem_biUnion.mp hyrem
      have hwnotY : w.1 ∉ Y := fun hwY => by
        obtain ⟨hyY, hcy⟩ := mem_compVertices.mp hyc
        have hcw : (G.induce (Y : Set V)).connectedComponentMk ⟨w.1, hwY⟩ = c :=
          (SimpleGraph.ConnectedComponent.sound
            (show (G.induce (Y : Set V)).Adj ⟨y.1, hyY⟩ ⟨w.1, hwY⟩
              from hadj).reachable).symm.trans hcy
        exact hwnotY₁ ((hY₁_mem w).mpr (Finset.mem_biUnion.mpr
          ⟨c, hcYrem, mem_compVertices.mpr ⟨hwY, hcw⟩⟩))
      have hwX : w.1 ∈ X := hYclosed (mem_openNbrs.mpr ⟨hwnotY, y.1, hYrem_subY hyrem, hadj⟩)
      exact (hX₁_mem w).mpr (Finset.mem_sdiff.mpr ⟨hwX, w.2⟩)
    have hstrict₁ : IsStrictReduciblePair G₁ ℓ X₁ Y₁ := by
      have := Fintype.ofFinite (G₁.induce (Y₁ : Set V₁)).ConnectedComponent
      refine isStrictReduciblePair_iff.mpr ⟨hX₁_ne, hX₁Y₁_disj, hY₁_closed, ?_, ?_⟩
      · intro c₁
        rw [heY₁_wt c₁]
        exact hYcomp_le (eY₁ c₁).1
      · let u_star₁ : X₁ := ⟨⟨u_star.1, hu_star_not⟩,
          (hX₁_mem _).mpr (Finset.mem_sdiff.mpr ⟨u_star.2, hu_star_not⟩)⟩
        let c_star_rem : Y_rem := ⟨c_star, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc_star_not⟩⟩
        let c_star₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent := eY₁.symm c_star_rem
        let toX : X₁ → X := fun u => ⟨u.1.1, (Finset.mem_sdiff.mp ((hX₁_mem u.1).mp u.2)).1⟩
        let f₁ : X₁ → (G₁.induce (Y₁ : Set V₁)).ConnectedComponent → ℕ :=
          fun u c₁ => f (toX u) (eY₁ c₁).1 + if u = u_star₁ ∧ c₁ = c_star₁ then 1 else 0
        have hadj_lift : ∀ (u : X₁) (c₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent),
            (componentQuotientGraph G X Y).Adj (.inl (toX u)) (.inr (eY₁ c₁).1) →
            (componentQuotientGraph G₁ X₁ Y₁).Adj (.inl u) (.inr c₁) := by
          intro u c₁ ⟨y, hcy, hadjG⟩
          have hyc : y.1 ∈ compVertices G (Y : Set V) (eY₁ c₁).1 :=
            mem_compVertices.mpr ⟨y.2, hcy⟩
          have hyrem : y.1 ∈ Y_remV := Finset.mem_biUnion.mpr ⟨(eY₁ c₁).1, (eY₁ c₁).2, hyc⟩
          let y₁ : V₁ := ⟨y.1, hYrem_out y.1 hyrem⟩
          have hy₁c : y₁ ∈ compVertices G₁ (Y₁ : Set V₁) c₁ := (heY₁_mem c₁ y₁).mpr hyc
          obtain ⟨hy₁Y₁, hc₁y₁⟩ := mem_compVertices.mp hy₁c
          exact ⟨⟨y₁, hy₁Y₁⟩, hc₁y₁, hadjG⟩
        refine ⟨f₁, isStrictWeightedQExpansion_iff.mpr ⟨isWeightedQExpansion_iff.mpr ⟨?_, ?_, ?_⟩,
          u_star₁, ?_⟩⟩
        · rw [isEdgeWeight_iff]
          intro u c₁ hna
          have hnaG : ¬ (componentQuotientGraph G X Y).Adj (.inl (toX u)) (.inr (eY₁ c₁).1) :=
            fun h => hna (hadj_lift u c₁ h)
          have hf0 : f (toX u) (eY₁ c₁).1 = 0 := isEdgeWeight_iff.mp hf_edge (toX u) (eY₁ c₁).1 hnaG
          have hnotstar : ¬ (u = u_star₁ ∧ c₁ = c_star₁) := by
            rintro ⟨rfl, rfl⟩
            have h1 : toX u_star₁ = u_star := Subtype.ext rfl
            have h2 : (eY₁ c_star₁).1 = c_star := by
              dsimp only [c_star₁]; rw [eY₁.apply_symm_apply]
            exact hnaG (h1 ▸ h2 ▸ hadj_star)
          simp only [f₁, hf0, hnotstar, ↓reduceIte, add_zero]
        · rw [satisfiesCapacity_iff]
          intro c₁
          rw [heY₁_wt c₁]
          let emb : X₁ ↪ X := ⟨toX,
            fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : X → V) h))⟩
          have hbase : ∑ u : X₁, f (toX u) (eY₁ c₁).1 =
              ∑ u ∈ Finset.univ.map emb, f u (eY₁ c₁).1 :=
            (Finset.sum_map Finset.univ emb (fun u => f u (eY₁ c₁).1)).symm
          by_cases hc_eq : c₁ = c_star₁
          · subst hc_eq
            have hstar_val : (eY₁ c_star₁).1 = c_star := by
              dsimp only [c_star₁]; rw [eY₁.apply_symm_apply]
            have hsum_f₁ : ∑ u : X₁, f₁ u c_star₁ =
                (∑ u : X₁, f (toX u) c_star) + 1 := by
              have : ∑ u : X₁, f₁ u c_star₁ =
                  (∑ u : X₁, f (toX u) (eY₁ c_star₁).1) +
                  ∑ u : X₁, (if u = u_star₁ ∧ c_star₁ = c_star₁ then 1 else 0) :=
                Finset.sum_add_distrib
              rw [this, hstar_val]
              simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hsum_f₁, hstar_val]
            have hu'_not : u' ∉ Finset.univ.map emb := by
              intro hmem
              obtain ⟨u, -, hu_eq⟩ := Finset.mem_map.mp hmem
              have hu_out : u.1.1 ∉ X' := (Finset.mem_sdiff.mp ((hX₁_mem u.1).mp u.2)).2
              have hval : u.1.1 = u'.1 := congrArg Subtype.val hu_eq
              exact hu_out (hval ▸ hu'X')
            have hsub : insert u' (Finset.univ.map emb) ⊆ Finset.univ := Finset.subset_univ _
            have hcap := satisfiesCapacity_iff.mp hf_cap c_star
            calc (∑ u : X₁, f (toX u) c_star) + 1
                ≤ (∑ u ∈ Finset.univ.map emb, f u c_star) + f u' c_star := by
                  rw [← hstar_val, hbase, hstar_val]; omega
              _ = ∑ u ∈ insert u' (Finset.univ.map emb), f u c_star := by
                  rw [Finset.sum_insert hu'_not, add_comm]
              _ ≤ ∑ u : X, f u c_star :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              _ ≤ componentWeight G Y c_star := hcap
          · have hsum_f₁ : ∑ u : X₁, f₁ u c₁ = ∑ u : X₁, f (toX u) (eY₁ c₁).1 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              simp only [f₁, hc_eq, and_false, ↓reduceIte, add_zero]
            rw [hsum_f₁, hbase]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Nat.zero_le _).trans (satisfiesCapacity_iff.mp hf_cap (eY₁ c₁).1)
        · rw [satisfiesDemand_iff]
          intro u
          have hzero_Y' : ∀ c ∈ Y', f (toX u) c = 0 := fun c hc =>
            isEdgeWeight_iff.mp hf_edge (toX u) c fun hadj =>
              (Finset.mem_sdiff.mp ((hX₁_mem u.1).mp u.2)).2
                ((Finset.mem_filter.mp hc).2 (toX u) hadj)
          have hsum_rem : ∑ c₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent,
              f (toX u) (eY₁ c₁).1 =
              ∑ c : (G.induce (Y : Set V)).ConnectedComponent, f (toX u) c := by
            rw [Fintype.sum_equiv eY₁ (fun c₁ => f (toX u) (eY₁ c₁).1)
              (fun c => f (toX u) c.1) fun _ => rfl]
            rw [Finset.sum_coe_sort Y_rem (fun c => f (toX u) c)]
            refine Finset.sum_subset (Finset.subset_univ Y_rem) fun c _ hc => ?_
            have hcY' : c ∈ Y' := by
              by_contra hnot
              exact hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            exact hzero_Y' c hcY'
          have hle : ∑ c₁, f (toX u) (eY₁ c₁).1 ≤ ∑ c₁, f₁ u c₁ :=
            Finset.sum_le_sum fun c₁ _ => Nat.le_add_right _ _
          exact ((satisfiesDemand_iff.mp hf_dem (toX u)).trans_eq hsum_rem.symm).trans hle
        · have hzero_Y' : ∀ c ∈ Y', f (toX u_star₁) c = 0 := fun c hc =>
            isEdgeWeight_iff.mp hf_edge (toX u_star₁) c fun hadj =>
              hu_star_not ((Finset.mem_filter.mp hc).2 (toX u_star₁) hadj)
          have hsum_rem : ∑ c₁ : (G₁.induce (Y₁ : Set V₁)).ConnectedComponent,
              f (toX u_star₁) (eY₁ c₁).1 =
              ∑ c : (G.induce (Y : Set V)).ConnectedComponent, f (toX u_star₁) c := by
            rw [Fintype.sum_equiv eY₁ (fun c₁ => f (toX u_star₁) (eY₁ c₁).1)
              (fun c => f (toX u_star₁) c.1) fun _ => rfl]
            rw [Finset.sum_coe_sort Y_rem (fun c => f (toX u_star₁) c)]
            refine Finset.sum_subset (Finset.subset_univ Y_rem) fun c _ hc => ?_
            have hcY' : c ∈ Y' := by
              by_contra hnot
              exact hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
            exact hzero_Y' c hcY'
          have hsum_split : ∑ c₁, f₁ u_star₁ c₁ =
              (∑ c₁, f (toX u_star₁) (eY₁ c₁).1) + 1 := by
            have : ∑ c₁, f₁ u_star₁ c₁ =
                (∑ c₁, f (toX u_star₁) (eY₁ c₁).1) +
                ∑ c₁, (if u_star₁ = u_star₁ ∧ c₁ = c_star₁ then 1 else 0) :=
              Finset.sum_add_distrib
            rw [this]
            simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [finsum_eq_sum_of_fintype, hsum_split, hsum_rem]
          have hdem := satisfiesDemand_iff.mp hf_dem (toX u_star₁)
          omega
    -- By iterated Lemma 13, `x|_{V₁}` is LP optimal on `G₁`.
    have hx₁_opt : IsLPOptimal G₁ ℓ (fun u : V₁ => x u.1) :=
      (lpOptimal_restrict_of_eq_one hx fun v hv => (Finset.mem_filter.mp hv).2).1
    -- By Lemma 14, some `u ∈ X₁` has `x u.1 = 1`, contradicting `u.1 ∉ X'`.
    obtain ⟨u, huX₁, hu1⟩ := exists_eq_one_of_strictReduciblePair hℓ hstrict₁ hx₁_opt
    have huXrem := (hX₁_mem u).mp huX₁
    exact (Finset.mem_sdiff.mp huXrem).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huXrem).1, hu1⟩)
  -- Step 2: Deduce `∀ w ∈ Y, x w = 0`.
  have hY_zero : ∀ w ∈ Y, x w = 0 := by
    have hsum := (sum_eq_card_of_lpOptimal_reduciblePair hℓ hred hx).1
    rw [Finset.sum_union hXYdisj] at hsum
    have hsumX : ∑ v ∈ X, x v = (X.card : K) := by
      rw [Finset.sum_congr rfl fun v hv => hX_one v hv, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumY : ∑ v ∈ Y, x v = 0 := by linarith
    have hbounds := (isLPFeasible_iff.mp (isLPOptimal_iff.mp hx).1).1
    exact fun w hw => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => (hbounds v).1).mp hsumY w hw
  exact ⟨hX_one, hY_zero⟩

/-- Every graph admitting a reducible pair admits a minimal reducible pair (by minimizing `|X|`). -/
theorem exists_minimalReduciblePair_of_exists [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hex : ∃ X Y : Finset V, IsReduciblePair G ℓ X Y) :
    ∃ X Y : Finset V, IsMinimalReduciblePair G ℓ X Y := by
  classical
  let P : ℕ → Prop := fun m => ∃ X Y : Finset V, IsReduciblePair G ℓ X Y ∧ X.card = m
  have hexP : ∃ m, P m := by
    obtain ⟨X, Y, hred⟩ := hex
    exact ⟨X.card, X, Y, hred, rfl⟩
  let m₀ := Nat.find hexP
  obtain ⟨X, Y, hred, hcard⟩ := Nat.find_spec hexP
  refine ⟨X, Y, isMinimalReduciblePair_iff.mpr ⟨hred, ?_⟩⟩
  rintro ⟨X', Y', hred', hX'ssub, _⟩
  have hlt : X'.card < m₀ := by dsimp only [m₀]; rw [← hcard]; exact Finset.card_lt_card hX'ssub
  exact Nat.find_min hexP hlt ⟨X', Y', hred', rfl⟩

/-- If `(X, Y)` is a reducible pair (`ℓ ≥ 1`) and `x` is any optimal LP solution, then setting
`X = 1` and `Y = 0` yields an optimal LP solution with the same objective value. In particular,
fixing `x v = 1` for any `v ∈ X` preserves the optimal LP value. -/
theorem exists_lpOptimal_eq_one_of_reduciblePair [Fintype V] {G : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {X Y : Finset V} (hred : IsReduciblePair G ℓ X Y) :
    ∃ x : V → K, IsLPOptimal G ℓ x ∧ (∀ u ∈ X, x u = 1) ∧ (∀ w ∈ Y, x w = 0) := by
  classical
  obtain ⟨x, hx⟩ := exists_lpOptimal (K := K) G ℓ
  obtain ⟨hx_feas, hx_opt⟩ := isLPOptimal_iff.mp hx
  obtain ⟨-, hXYdisj, hYclosed, hYcomp_le, -⟩ := isReduciblePair_iff.mp hred
  let x' : V → K := fun v => if v ∈ X then 1 else if v ∈ Y then 0 else x v
  have hx'_feas : IsLPFeasible G ℓ x' :=
    isLPFeasible_set_one_zero hYclosed hYcomp_le hx_feas
  have hsum_XY := (sum_eq_card_of_lpOptimal_reduciblePair hℓ hred hx).1
  have hsum_eq : ∑ v : V, x' v = ∑ v : V, x v := by
    rw [← Finset.sum_add_sum_compl (X ∪ Y) x', ← Finset.sum_add_sum_compl (X ∪ Y) x]
    have h1 : ∑ v ∈ X ∪ Y, x' v = ∑ v ∈ X ∪ Y, x v := by
      rw [hsum_XY, Finset.sum_union hXYdisj]
      have hX : ∑ v ∈ X, x' v = (X.card : K) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : K))
            fun v hv => by simp only [x', hv, ↓reduceIte],
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hY : ∑ v ∈ Y, x' v = 0 := Finset.sum_eq_zero fun v hv => by
        have hvX : v ∉ X := Finset.disjoint_right.mp hXYdisj hv
        simp only [x', hvX, hv, ↓reduceIte]
      rw [hX, hY, add_zero]
    have h2 : ∑ v ∈ (X ∪ Y)ᶜ, x' v = ∑ v ∈ (X ∪ Y)ᶜ, x v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hnot := Finset.mem_compl.mp hv
      have hvX : v ∉ X := fun h => hnot (Finset.mem_union_left _ h)
      have hvY : v ∉ Y := fun h => hnot (Finset.mem_union_right _ h)
      simp only [x', hvX, hvY, ↓reduceIte]
    rw [h1, h2]
  refine ⟨x', isLPOptimal_iff.mpr ⟨hx'_feas, fun y hy => hsum_eq ▸ hx_opt y hy⟩,
    fun u hu => by simp only [x', hu, ↓reduceIte], fun w hw => by
      have hwX : w ∉ X := Finset.disjoint_right.mp hXYdisj hw
      simp only [x', hwX, hw, ↓reduceIte]⟩

/-- **Counterexample to the literal statement of Lemma 16 (`\label{ker}`, `main.tex:364-375`)**:
Without removing connected components of order `≤ ℓ`, on the edgeless graph `⊥` on `Fin (2 * ℓ * k)`
(`ℓ, k ≥ 1`), the instance is a YES-instance of $\ell$-COC, `x ≡ 0` is the unique optimal LP
solution (value `0`), every `x_v = 1` LP has strictly larger optimal value `1`, and no reducible
pair exists — so literal Steps 1–4 reach Step 4 and declare a YES-instance to be a NO-instance. -/
theorem ker_literal_counterexample {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    let G : SimpleGraph (Fin (2 * ℓ * k)) := ⊥
    IsCOCYesInstance G ℓ k ∧
    IsLPOptimal G ℓ (fun _ => (0 : K)) ∧
    (∀ (v : Fin (2 * ℓ * k)) (y : Fin (2 * ℓ * k) → K),
      IsLPFeasible G ℓ y → y v = 1 → (∑ _u : Fin (2 * ℓ * k), (0 : K)) < ∑ u, y u) ∧
    ¬ ∃ X Y : Finset (Fin (2 * ℓ * k)), IsReduciblePair G ℓ X Y := by
  intro G
  obtain ⟨_, _, hyes, hnored⟩ := redexist_literal_counterexample hℓ hk
  refine ⟨hyes, ?_, ?_, hnored⟩
  · refine isLPOptimal_iff.mpr ⟨isLPFeasible_iff.mpr ⟨fun _ => ⟨le_rfl, zero_le_one⟩,
      fun C hCcard hCconn => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
      obtain ⟨w⟩ := (isConnectedSubset_iff.mp hCconn).preconnected ⟨a, ha⟩ ⟨b, hb⟩
      cases w with
      | nil => exact absurd rfl hne
      | cons hadj _ => exact False.elim hadj
    · rw [Finset.sum_const_zero]
      exact Finset.sum_nonneg fun v _ => ((isLPFeasible_iff.mp hy).1 v).1
  · intro v y hy hv1
    rw [Finset.sum_const_zero]
    have hnonneg : ∀ u ∈ (Finset.univ : Finset (Fin (2 * ℓ * k))), (0 : K) ≤ y u :=
      fun u _ => ((isLPFeasible_iff.mp hy).1 u).1
    have h1 : (1 : K) ≤ ∑ u, y u := hv1 ▸ Finset.single_le_sum hnonneg (Finset.mem_univ v)
    linarith

/-- **Lemma 16 (repaired mathematical core, `main.tex:364-375`)**:
Suppose `ℓ, k ≥ 1`, every connected component of `G` has order `> ℓ`, `2ℓk ≤ |V(G)|`, and
`(G, k)` is a YES-instance of $\ell$-COC. Let `x₀` be any optimal LP solution on `G`, and for each
vertex `v`, let `x_v` be any optimal LP solution on `G - v` extended by `x_v v = 1`. Then there
exists `v : V` such that `x_v` has the same objective value as `x₀` AND there is a reducible pair
`(X, Y)` with `X ⊆ {u | x_v u = 1}` and `Y ⊆ {u | x_v u = 0}`. -/
theorem ker_step_sound_and_complete [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    (hnosmall : NoSmallComponents G ℓ)
    (hcard : 2 * ℓ * k ≤ Fintype.card V)
    (hyes : IsCOCYesInstance G ℓ k)
    {x₀ : V → K} (hx₀ : IsLPOptimal G ℓ x₀)
    (x_ext : V → V → K)
    (hx_ext_one : ∀ v, x_ext v v = 1)
    (hx_ext_opt : ∀ v, IsLPOptimal (G.induce ({u : V | u ≠ v})) ℓ
      (fun u : {u : V | u ≠ v} => x_ext v u.1)) :
    ∃ v : V,
      (∑ u : V, x_ext v u = ∑ u : V, x₀ u) ∧
      ∃ X Y : Finset V,
        IsReduciblePair G ℓ X Y ∧
        (∀ u ∈ X, x_ext v u = 1) ∧
        (∀ w ∈ Y, x_ext v w = 0) := by
  obtain ⟨X₀, Y₀, hred₀, _⟩ :=
    exists_reduciblePair_of_noSmallComponents hℓ hk hnosmall hcard hyes
  obtain ⟨X, Y, hmin⟩ := exists_minimalReduciblePair_of_exists ⟨X₀, Y₀, hred₀⟩
  have hred : IsReduciblePair G ℓ X Y := (isMinimalReduciblePair_iff.mp hmin).1
  obtain ⟨hXne, -⟩ := isReduciblePair_iff.mp hred
  obtain ⟨v, hvX⟩ := hXne
  obtain ⟨x_star, hx_star_opt, hx_star_X, _⟩ :=
    exists_lpOptimal_eq_one_of_reduciblePair (K := K) hℓ hred
  have hx_star_v : x_star v = 1 := hx_star_X v hvX
  have hx_star_sub := lpOptimal_restrict_erase hx_star_opt hx_star_v
  have hsub_eq : ∑ u : {u : V | u ≠ v}, x_ext v u.1 = ∑ u : {u : V | u ≠ v}, x_star u.1 :=
    lpOptimal_sum_eq (hx_ext_opt v) hx_star_sub.1
  have hsplit_sum : ∀ f : V → K, ∑ u : V, f u = f v + ∑ u : {u : V | u ≠ v}, f u.1 := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
    have h2 : ∑ u : {u : V | u ≠ v}, f u.1 = ∑ u ∈ Finset.univ.erase v, f u := by
      let e : {u : V | u ≠ v} ≃ Finset.univ.erase v :=
        { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
          invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.sum_coe_sort (Finset.univ.erase v)]
      exact Fintype.sum_equiv e (fun u => f u.1) (fun u => f u.1) fun _ => rfl
    rw [h2, h1]
  have hval_eq : ∑ u : V, x_ext v u = ∑ u : V, x₀ u := by
    rw [hsplit_sum (x_ext v), hx_ext_one v, hsub_eq, hx_star_sub.2,
      lpOptimal_sum_eq hx_star_opt hx₀]
    linarith
  -- Show `x_ext v` is LP optimal on `G`.
  have hx_ext_feas : IsLPFeasible G ℓ (x_ext v) := by
    obtain ⟨hsub_bounds, hsub_conn⟩ := isLPFeasible_iff.mp (isLPOptimal_iff.mp (hx_ext_opt v)).1
    rw [isLPFeasible_iff]
    refine ⟨fun u => ?_, fun C hCcard hCconn => ?_⟩
    · by_cases huv : u = v
      · rw [huv, hx_ext_one v]; exact ⟨zero_le_one, le_rfl⟩
      · exact hsub_bounds ⟨u, huv⟩
    · by_cases hvC : v ∈ C
      · have hnonneg : ∀ u ∈ C, (0 : K) ≤ x_ext v u := fun u _ => by
          by_cases huv : u = v
          · rw [huv, hx_ext_one v]; exact zero_le_one
          · exact (hsub_bounds ⟨u, huv⟩).1
        calc (1 : K) = x_ext v v := (hx_ext_one v).symm
          _ ≤ ∑ u ∈ C, x_ext v u := Finset.single_le_sum hnonneg hvC
      · have hC_ne : ∀ u ∈ C, u ≠ v := fun u hu h => hvC (h ▸ hu)
        let C' : Finset {u : V | u ≠ v} := C.attach.image fun u => ⟨u.1, hC_ne u.1 u.2⟩
        have hC'card : C'.card = ℓ + 1 := by
          rw [Finset.card_image_of_injective, Finset.card_attach, hCcard]
          intro a b h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
        have hC'conn : IsConnectedSubset (G.induce ({u : V | u ≠ v})) C' := by
          rw [isConnectedSubset_iff] at hCconn ⊢
          have : Nonempty (C' : Set {u : V | u ≠ v}) :=
            (Finset.card_pos.mp (by omega : 0 < C'.card)).coe_sort
          refine ⟨fun a b => ?_⟩
          obtain ⟨a₀, _, hav⟩ := Finset.mem_image.mp a.2
          obtain ⟨b₀, _, hbv⟩ := Finset.mem_image.mp b.2
          let hom : (G.induce (C : Set V)) →g
              ((G.induce ({u : V | u ≠ v})).induce (C' : Set {u : V | u ≠ v})) :=
            ⟨fun u => ⟨⟨u.1, hC_ne u.1 u.2⟩,
              Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩⟩, fun h => h⟩
          have hr := (hCconn.preconnected a₀ b₀).map hom
          rwa [show hom a₀ = a from Subtype.ext hav,
            show hom b₀ = b from Subtype.ext hbv] at hr
        have hsum := hsub_conn C' hC'card hC'conn
        have hsum_eq : ∑ u ∈ C', x_ext v u.1 = ∑ u ∈ C, x_ext v u := by
          rw [Finset.sum_image
            (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))]
          exact Finset.sum_attach C (x_ext v)
        rwa [hsum_eq] at hsum
  have hx_ext_Gopt : IsLPOptimal G ℓ (x_ext v) :=
    isLPOptimal_iff.mpr ⟨hx_ext_feas, fun y hy => hval_eq ▸ (isLPOptimal_iff.mp hx₀).2 y hy⟩
  obtain ⟨hX1, hY0⟩ :=
    eq_one_and_zero_of_minimalReduciblePair hℓ hmin hx_ext_Gopt ⟨v, hvX, hx_ext_one v⟩
  exact ⟨v, hval_eq, X, Y, hred, hX1, hY0⟩

end LPKernel

end Papers.arxiv_1610_04711
