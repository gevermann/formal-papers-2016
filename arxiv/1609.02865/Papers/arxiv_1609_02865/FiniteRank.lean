module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla,
"Classifying locally compact semitopological polycyclic monoids",
arXiv:1609.02865 (v2), https://arxiv.org/abs/1609.02865v2.
Original paper copyright (c) 2016 Serhii Bardyla, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Structure
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Separation.Hausdorff
import PaperLib.GroupTheory.InverseSemigroup.PolycyclicMonoid.Submonoid
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Isolated Nonzero Points, Green's $\mathcal{R}$-Classes, and Finite-Rank Compactness

Formalization (under standard Lean axioms) of Lemmas 1–9 of Serhii Bardyla,
*Classifying locally compact semitopological polycyclic monoids* (`arXiv:1609.02865v2`),
establishing that in any Hausdorff semitopological polycyclic monoid $S$ every nonzero point is
isolated, compact zero-neighborhood differences are finite, every compact neighborhood of zero
in a non-discrete locally compact semitopological polycyclic monoid has infinite intersection
with every nonzero Green $\mathcal{R}$-class, and when the polycyclic generating set $\Lambda$ is
finite, every compact neighborhood $U_0$ of zero has finite complement $S \setminus U_0$.

## Main declarations

- `Semigroup.finite_mul_eq_fiber` (imported from
  `PaperLib.GroupTheory.PolycyclicMonoid.Structure`): Lemma 1,
  finiteness of $\{x \in S \mid a x b = c\}$ for nonzero $a, b, c \in S$.
- `Papers.arxiv_1609_02865.isOpen_singleton_of_ne_zero`: Lemma 2,
  openness of $\{a\}$ for every nonzero element $a \in S$.
- `Papers.arxiv_1609_02865.isOpen_of_zero_notMem`,
  `Papers.arxiv_1609_02865.isClosed_of_zero_mem`,
  `Papers.arxiv_1609_02865.not_isOpen_singleton_zero`,
  `Papers.arxiv_1609_02865.infinite_of_mem_nhds_zero`: topological consequences of
  isolated nonzero points.
- `finite_diff_of_isCompact_of_mem_nhds_zero`: Lemma 3, finiteness of $U_0 \setminus V_0$ for
  compact $U_0$ and $V_0 \in \mathcal{N}(0)$.
- `Semigroup.exists_mem_posSubmonoid_greenRClass_eq` (imported from
  `PaperLib.GroupTheory.PolycyclicMonoid.Structure`): Lemma 4, representation
  $\mathcal{R}_x = \mathcal{R}_{u^*} = \mathcal{R}_{u^* u}$ with $u \in S^+$ for $x \neq 0$.
- `Papers.arxiv_1609_02865.exists_infinite_greenRClass_inter`: Lemma 5,
  existence of an $\mathcal{R}$-class having infinite intersection with $U_0$.
- `infinite_inter_greenRClass_of_ne_zero`: Lemma 6, infinitude of $U_0 \cap \mathcal{R}_a$ for
  every nonzero $a \in S$.
- `finite_greenRClass_one_diff_of_finite`: Lemma 7, finiteness of $\mathcal{R}_1 \setminus U_0$
  when $\Lambda$ is finite.
- `finite_greenRClass_diff_of_finite`: Lemma 8, finiteness of $\mathcal{R}_x \setminus U_0$ for
  every $x \in S$ when $\Lambda$
  is finite.
- `Papers.arxiv_1609_02865.finite_compl_of_finite`: Lemma 9,
  finiteness of $S \setminus U_0$ when $\Lambda$ is finite.

## Source correspondence

- `main.tex` (`arXiv:1609.02865v2`):
  - Lemma 1 (`\label{proposition-2.8}`, lines 128–130):
    `Semigroup.finite_mul_eq_fiber` (`PaperLib.GroupTheory.PolycyclicMonoid.Structure`)
  - Lemma 2 (`\label{l:1}`, lines 134–142):
    `Papers.arxiv_1609_02865.isOpen_singleton_of_ne_zero`,
    `Papers.arxiv_1609_02865.isOpen_of_zero_notMem`,
    `Papers.arxiv_1609_02865.isClosed_of_zero_mem`,
    `Papers.arxiv_1609_02865.not_isOpen_singleton_zero`,
    `Papers.arxiv_1609_02865.infinite_of_mem_nhds_zero`
  - Lemma 3 (`\label{l1}`, lines 147–148):
    `Papers.arxiv_1609_02865.finite_diff_of_isCompact_of_mem_nhds_zero`
  - Lemma 4 (`\label{l:new}`, lines 154–158):
    `Semigroup.exists_mem_posSubmonoid_greenRClass_eq`
    (`PaperLib.GroupTheory.PolycyclicMonoid.Structure`)
  - Lemma 5 (`\label{l2}`, lines 162–168):
    `Papers.arxiv_1609_02865.exists_infinite_greenRClass_inter`
  - Lemma 6 (`\label{l3}`, lines 170–175):
    `Papers.arxiv_1609_02865.infinite_inter_greenRClass_of_ne_zero`
  - Lemma 7 (`\label{l4}`, lines 182–191):
    `Papers.arxiv_1609_02865.finite_greenRClass_one_diff_of_finite`
  - Lemma 8 (`\label{l:8}`, lines 194–199):
    `Papers.arxiv_1609_02865.finite_greenRClass_diff_of_finite`
  - Lemma 9 (`\label{main}`, lines 203–208):
    `Papers.arxiv_1609_02865.finite_compl_of_finite`
-/

@[expose] public section

universe u

namespace Papers.arxiv_1609_02865

open Filter Set Topology Semigroup PaperLib.Semigroup
open scoped PaperLib.Semigroup

/-! ### 1. Isolated Nonzero Points and Compact Zero-Neighborhood Differences -/

private lemma exists_mul_gen_of_ne_one {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {w : posSubmonoid Λ} (hw : w ≠ 1) :
    ∃ u' ∈ posSubmonoid Λ, ∃ g₀ ∈ Λ, (w : S) = u' * g₀ := by
  let w₀ : FreeMonoid Λ := (posSubmonoidMulEquiv hΛ).symm w
  have hw₀ : w₀ ≠ 1 := fun h1 ↦
    hw ((posSubmonoidMulEquiv hΛ).symm.injective (h1.trans (map_one _).symm))
  rcases List.eq_nil_or_concat w₀.toList with hnil | ⟨l', g₀, hconcat⟩
  · exact False.elim (hw₀ (FreeMonoid.ext hnil))
  · let u' : posSubmonoid Λ := posSubmonoidMulEquiv hΛ (FreeMonoid.ofList l')
    have hw₀_eq : w₀ = FreeMonoid.ofList l' * FreeMonoid.of g₀ := by
      rw [← FreeMonoid.ofList_toList w₀, hconcat, List.concat_eq_append, FreeMonoid.ofList_append,
        FreeMonoid.ofList_singleton]
    have hw_eq : w = u' * posSubmonoidMulEquiv hΛ (FreeMonoid.of g₀) := by
      calc w = posSubmonoidMulEquiv hΛ w₀ := ((posSubmonoidMulEquiv hΛ).apply_symm_apply w).symm
        _ = u' * posSubmonoidMulEquiv hΛ (FreeMonoid.of g₀) := by rw [hw₀_eq, map_mul]
    refine ⟨u'.1, u'.2, g₀.1, g₀.2, ?_⟩
    simpa only [MulMemClass.coe_mul, posSubmonoidMulEquiv_of] using congrArg Subtype.val hw_eq

private lemma isOpen_singleton_one {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] :
    IsOpen ({(1 : S)} : Set S) := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  obtain ⟨g, hg, h, hh, hgh⟩ := hΛ.nontrivial
  let e : S := star g * g
  have he_ne_one : e ≠ 1 := fun he1 ↦ hΛ.ne_zero_of_mem hh <| by
    calc h = h * 1 := (mul_one h).symm
      _ = (h * star g) * g := by rw [← he1, mul_assoc]
      _ = 0 := by rw [hΛ.mul_star_eq_zero_of_ne hh hg hgh.symm, zero_mul]
  have he_ne_zero : e ≠ 0 := fun he0 ↦ hΛ.zero_ne_one <| by
    calc (0 : S) = g * e * star g := by rw [he0, mul_zero, zero_mul]
      _ = (g * star g) * (g * star g) := by simp only [e, mul_assoc]
      _ = 1 := by rw [hΛ.mul_star_self hg, one_mul]
  let L₁ : Set S := {x : S | e * x = x}
  let L₂ : Set S := {x : S | x * e = x}
  let W₁ : Set S := (e * ·) ⁻¹' {(0 : S)}ᶜ
  let W₂ : Set S := (· * e) ⁻¹' {(0 : S)}ᶜ
  let U₁ : Set S := (L₁ ∪ L₂)ᶜ ∩ W₁ ∩ W₂
  have hL₁ : IsClosed L₁ := isClosed_eq (continuous_const_mul e) continuous_id
  have hL₂ : IsClosed L₂ := isClosed_eq (continuous_mul_const e) continuous_id
  have hW₁ : IsOpen W₁ := isClosed_singleton.isOpen_compl.preimage (continuous_const_mul e)
  have hW₂ : IsOpen W₂ := isClosed_singleton.isOpen_compl.preimage (continuous_mul_const e)
  have hU₁_open : IsOpen U₁ := ((hL₁.union hL₂).isOpen_compl.inter hW₁).inter hW₂
  have h1_mem : (1 : S) ∈ U₁ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (h1L₁ | h1L₂)
      · exact he_ne_one (by simpa only [L₁, mem_ofPred_eq, mul_one] using h1L₁)
      · exact he_ne_one (by simpa only [L₂, mem_ofPred_eq, one_mul] using h1L₂)
    · simpa only [W₁, mem_preimage, mem_compl_iff, mem_singleton_iff, mul_one] using he_ne_zero
    · simpa only [W₂, mem_preimage, mem_compl_iff, mem_singleton_iff, one_mul] using he_ne_zero
  have hU₁_sub : U₁ ⊆ {(1 : S)} := by
    intro x ⟨⟨hxL, hxW₁⟩, hxW₂⟩
    simp only [W₁, W₂, mem_preimage, mem_compl_iff, mem_singleton_iff] at hxW₁ hxW₂
    have hx0 : x ≠ 0 := fun hx0 ↦ hxW₁ (by rw [hx0, mul_zero])
    obtain ⟨⟨u, v⟩, huv, -⟩ := existsUnique_posSubmonoid_normalForm hΛ hx0
    have hu1 : u = 1 := by
      by_contra hu_ne
      obtain ⟨u', _, g₀, hg₀, hu_eq⟩ := exists_mul_gen_of_ne_one hΛ hu_ne
      by_cases hg₀g : g₀ = g
      · refine hxL (Or.inl ?_)
        change e * x = x
        calc e * x = star g * (g * star g) * star u' * (v : S) := by
              rw [← huv, hu_eq, hg₀g, star_mul]; simp only [e, mul_assoc]
          _ = x := by
              rw [hΛ.mul_star_self hg, mul_one, ← star_mul, ← hg₀g, ← hu_eq, huv]
      · refine hxW₁ ?_
        calc e * x = star g * (g * star g₀) * star u' * (v : S) := by
              rw [← huv, hu_eq, star_mul]; simp only [e, mul_assoc]
          _ = 0 := by
              rw [hΛ.mul_star_eq_zero_of_ne hg hg₀ (Ne.symm hg₀g), mul_zero, zero_mul, zero_mul]
    have hv1 : v = 1 := by
      by_contra hv_ne
      obtain ⟨v', _, g₀, hg₀, hv_eq⟩ := exists_mul_gen_of_ne_one hΛ hv_ne
      by_cases hg₀g : g₀ = g
      · refine hxL (Or.inr ?_)
        change x * e = x
        calc x * e = star (u : S) * v' * (g * star g) * g := by
              rw [← huv, hv_eq, hg₀g]; simp only [e, mul_assoc]
          _ = x := by
              rw [hΛ.mul_star_self hg, mul_one, mul_assoc, ← hg₀g, ← hv_eq, huv]
      · refine hxW₂ ?_
        calc x * e = star (u : S) * v' * (g₀ * star g) * g := by
              rw [← huv, hv_eq]; simp only [e, mul_assoc]
          _ = 0 := by
              rw [hΛ.mul_star_eq_zero_of_ne hg₀ hg hg₀g, mul_zero, zero_mul]
    rw [mem_singleton_iff, ← huv, hu1, hv1, OneMemClass.coe_one, star_one, one_mul]
  have hU₁_eq : U₁ = {(1 : S)} := Subset.antisymm hU₁_sub (singleton_subset_iff.mpr h1_mem)
  exact hU₁_eq ▸ hU₁_open

/-- Every nonzero element `a` of a Hausdorff semitopological polycyclic monoid `S` is an isolated
point (`{a}` is open in `S`). -/
theorem isOpen_singleton_of_ne_zero {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] {a : S} (ha : a ≠ 0) :
    IsOpen ({a} : Set S) := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  obtain ⟨⟨u, v⟩, huv, -⟩ := existsUnique_posSubmonoid_normalForm hΛ ha
  let O_a : Set S := {x : S | (u : S) * x * star (v : S) = 1}
  have hf_cont : Continuous (fun x : S ↦ (u : S) * x * star (v : S)) :=
    (continuous_mul_const (star (v : S))).comp (continuous_const_mul (u : S))
  have hO_open : IsOpen O_a := isOpen_singleton_one.preimage hf_cont
  have ha_mem : a ∈ O_a := by
    change (u : S) * a * star (v : S) = 1
    calc (u : S) * a * star (v : S)
        = ((u : S) * star (u : S)) * ((v : S) * star (v : S)) := by
          rw [← huv]; simp only [mul_assoc]
      _ = 1 := by
          rw [mul_star_self_of_mem_posSubmonoid hΛ u.2,
            mul_star_self_of_mem_posSubmonoid hΛ v.2, one_mul]
  have hO_fin : O_a.Finite :=
    finite_mul_eq_fiber (ne_zero_of_mem_posSubmonoid hΛ u.2)
      (InverseMonoidWithZero.star_eq_zero.not.mpr (ne_zero_of_mem_posSubmonoid hΛ v.2))
      hΛ.zero_ne_one.symm
  have h_eq : ({a} : Set S) = O_a ∩ (O_a \ {a})ᶜ := by
    ext x
    simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    exact ⟨by rintro rfl; exact ⟨ha_mem, fun ⟨_, hne⟩ ↦ hne rfl⟩,
      fun ⟨hxO, hnot⟩ ↦ Classical.byContradiction fun hne ↦ hnot ⟨hxO, hne⟩⟩
  rw [h_eq]
  exact hO_open.inter hO_fin.sdiff.isClosed.isOpen_compl

/-- Every subset of a Hausdorff semitopological polycyclic monoid avoiding `0` is open. -/
theorem isOpen_of_zero_notMem {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] {A : Set S}
    (hA : (0 : S) ∉ A) : IsOpen A :=
  isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨{x}, singleton_subset_iff.mpr hx, isOpen_singleton_of_ne_zero fun hx0 ↦ hA (hx0 ▸ hx), rfl⟩

/-- Every subset of a Hausdorff semitopological polycyclic monoid containing `0` is closed. -/
theorem isClosed_of_zero_mem {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S] {C : Set S}
    (hC : (0 : S) ∈ C) : IsClosed C :=
  isOpen_compl_iff.mp (isOpen_of_zero_notMem (notMem_compl_iff.mpr hC))

/-- In a non-discrete Hausdorff semitopological polycyclic monoid, `{0}` is not open. -/
theorem not_isOpen_singleton_zero {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S]
    (hnd : ¬ DiscreteTopology S) : ¬ IsOpen ({(0 : S)} : Set S) :=
  fun h0 ↦ hnd <| discreteTopology_iff_isOpen_singleton.mpr fun a ↦ by
    by_cases ha : a = 0
    · exact ha ▸ h0
    · exact isOpen_singleton_of_ne_zero ha

/-- Every neighborhood of `0` in a non-discrete Hausdorff semitopological polycyclic monoid is
infinite. -/
theorem infinite_of_mem_nhds_zero {S : Type u} [InverseMonoidWithZero S] [IsPolycyclicMonoid S]
    [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S]
    (hnd : ¬ DiscreteTopology S) {U₀ : Set S} (hU₀ : U₀ ∈ 𝓝 (0 : S)) : U₀.Infinite := by
  intro hfin
  obtain ⟨W, hWU₀, hW_open, h0W⟩ := mem_nhds_iff.mp hU₀
  have hW_diff_fin : (W \ {0}).Finite := hfin.subset (sdiff_subset.trans hWU₀)
  have h_zero_eq : ({(0 : S)} : Set S) = W ∩ (W \ {0})ᶜ := by
    ext x
    simp only [mem_singleton_iff, mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    exact ⟨by rintro rfl; exact ⟨h0W, fun ⟨_, hne⟩ ↦ hne rfl⟩,
      fun ⟨hxW, hnot⟩ ↦ Classical.byContradiction fun hne ↦ hnot ⟨hxW, hne⟩⟩
  refine not_isOpen_singleton_zero hnd ?_
  rw [h_zero_eq]
  exact hW_open.inter hW_diff_fin.isClosed.isOpen_compl

/-- For any compact subset `U₀` and neighborhood `V₀ ∈ 𝓝 0` in a Hausdorff semitopological
polycyclic monoid `S`, the set difference `U₀ \ V₀` is finite. -/
theorem finite_diff_of_isCompact_of_mem_nhds_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [SeparatelyContinuousMul S]
    {U₀ V₀ : Set S} (hU₀ : IsCompact U₀) (hV₀ : V₀ ∈ 𝓝 (0 : S)) : (U₀ \ V₀).Finite := by
  obtain ⟨W, hWV₀, hW_open, h0W⟩ := mem_nhds_iff.mp hV₀
  let K : Set S := U₀ \ W
  have hK_comp : IsCompact K := hU₀.inter_right hW_open.isClosed_compl
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ ({(x : S)} : Set S))
    (fun x ↦ isOpen_singleton_of_ne_zero fun hx0 ↦ x.2.2 (hx0 ▸ h0W))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_singleton x⟩)
  have hK_fin : K.Finite :=
    (t.finite_toSet.biUnion fun x _ ↦ finite_singleton (x : S)).subset ht
  exact hK_fin.subset (sdiff_subset_sdiff_right hWV₀)

/-! ### 2. Green's $\mathcal{R}$-Classes and Zero-Neighborhood Intersections -/

private lemma exists_compact_nhds_zero_subset {S : Type u} [Zero S] [TopologicalSpace S]
    [LocallyCompactSpace S] {W U₀ : Set S} (hW : W ∈ 𝓝 (0 : S)) (hU₀ : U₀ ∈ 𝓝 (0 : S)) :
    ∃ V₀ ∈ 𝓝 (0 : S), IsCompact V₀ ∧ V₀ ⊆ W ∩ U₀ := by
  obtain ⟨V₀, ⟨hV₀_nhds, hV₀_comp⟩, hV₀_sub⟩ :=
    ((compact_basis_nhds (0 : S)).mem_iff).mp (Filter.inter_mem hW hU₀)
  exact ⟨V₀, hV₀_nhds, hV₀_comp, hV₀_sub⟩

private lemma mul_right_injective_of_mem {S : Type u} [InverseMonoidWithZero S] {Λ : Set S}
    (hΛ : IsPolycyclicGeneratingSet Λ) {g : S} (hg : g ∈ Λ) :
    Function.Injective (· * g : S → S) := fun x y hxy ↦ by
  simpa only [mul_assoc, hΛ.mul_star_self hg, mul_one] using congrArg (· * star g) hxy

private lemma exists_max_posWordLength_star_mul_mem {S : Type u} [InverseMonoidWithZero S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) {P : Set S} (u : posSubmonoid Λ)
    (hfin : (greenRClass (star (u : S)) ∩ P).Finite)
    (hne : (greenRClass (star (u : S)) ∩ P).Nonempty) :
    ∃ v : posSubmonoid Λ, star (u : S) * (v : S) ∈ P ∧
      ∀ g ∈ Λ, star (u : S) * (v : S) * g ∉ P := by
  let φ : posSubmonoid Λ → S := fun v ↦ star (u : S) * (v : S)
  have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦
    ((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp h).2
  let M : Set (posSubmonoid Λ) := {v : posSubmonoid Λ | φ v ∈ P}
  have hM_sub : M ⊆ φ ⁻¹' (greenRClass (star (u : S)) ∩ P) := fun v hv ↦ by
    refine ⟨?_, hv⟩
    rw [greenRClass_star_pos hΛ u.2]
    exact ⟨v.1, v.2, rfl⟩
  have hM_fin : M.Finite := (hfin.preimage hφ_inj.injOn).subset hM_sub
  have hM_ne : M.Nonempty := by
    obtain ⟨x, hxR, hxP⟩ := hne
    rw [greenRClass_star_pos hΛ u.2] at hxR
    obtain ⟨v₀, hv₀, rfl⟩ := hxR
    exact ⟨⟨v₀, hv₀⟩, hxP⟩
  obtain ⟨v, hvF, hvmax⟩ := Finset.exists_max_image hM_fin.toFinset (posWordLength hΛ)
    (hM_fin.toFinset_nonempty.mpr hM_ne)
  refine ⟨v, hM_fin.mem_toFinset.mp hvF, fun g hg hvgP ↦ ?_⟩
  let w : posSubmonoid Λ := v * ⟨g, mem_posSubmonoid_of_mem hg⟩
  have hwM : w ∈ M := by
    change star (u : S) * ((v : S) * g) ∈ P
    rwa [← mul_assoc]
  have hle : posWordLength hΛ w ≤ posWordLength hΛ v := hvmax w (hM_fin.mem_toFinset.mpr hwM)
  have hlen : posWordLength hΛ w = posWordLength hΛ v + 1 := by
    rw [posWordLength_mul, posWordLength_gen hΛ hg]
  omega

private lemma exists_infinite_subset_mul_gen_notMem {S : Type u} [InverseMonoidWithZero S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) {P : Set S} (hP_inf : (P \ {0}).Infinite)
    (hfin_each : ∀ u : posSubmonoid Λ, (greenRClass (star (u : S)) ∩ P).Finite) :
    ∃ C ⊆ P, C.Infinite ∧ ∀ g ∈ Λ, ∀ c ∈ C, c * g ∉ P := by
  let B : Set (posSubmonoid Λ) :=
    {u : posSubmonoid Λ | (greenRClass (star (u : S)) ∩ P).Nonempty}
  have hB_inf : B.Infinite := by
    intro hB_fin
    have hsub : P \ {0} ⊆ ⋃ u ∈ B, (greenRClass (star (u : S)) ∩ P) := by
      intro x ⟨hxP, hx0⟩
      obtain ⟨u₀, hu₀, hxu₀, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hx0
      have hxR : x ∈ greenRClass (star u₀) := hxu₀ ▸ GreenR.refl x
      exact mem_biUnion (x := (⟨u₀, hu₀⟩ : posSubmonoid Λ)) ⟨x, hxR, hxP⟩ ⟨hxR, hxP⟩
    exact hP_inf ((hB_fin.biUnion fun u _ ↦ hfin_each u).subset hsub)
  have hchoice : ∀ u : B, ∃ v : posSubmonoid Λ,
      star (u.1 : S) * (v : S) ∈ P ∧ ∀ g ∈ Λ, star (u.1 : S) * (v : S) * g ∉ P :=
    fun u ↦ exists_max_posWordLength_star_mul_mem hΛ u.1 (hfin_each u.1) u.2
  choose v hvP hv_notMem using hchoice
  let ψ : B → S := fun u ↦ star (u.1 : S) * (v u : S)
  have hψ_inj : Function.Injective ψ := fun u₁ u₂ h ↦
    Subtype.ext (((star_mul_eq_star_mul_iff_of_mem_posSubmonoid hΛ).mp h).1)
  have : Infinite B := hB_inf.to_subtype
  refine ⟨range ψ, ?_, infinite_range_of_injective hψ_inj, ?_⟩
  · rintro _ ⟨u, rfl⟩; exact hvP u
  · rintro g hg _ ⟨u, rfl⟩; exact hv_notMem u g hg

/-- Every compact neighborhood `U₀` of `0` in a non-discrete locally compact Hausdorff
semitopological polycyclic monoid `S` has infinite intersection with some Green
$\mathcal{R}$-class of `S`. -/
theorem exists_infinite_greenRClass_inter {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) :
    ∃ a : S, (U₀ ∩ greenRClass a).Infinite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  by_contra hnot
  have hfin_all : ∀ a : S, (greenRClass a ∩ U₀).Finite := fun a ↦
    inter_comm U₀ (greenRClass a) ▸ not_infinite.mp fun h ↦ hnot ⟨a, h⟩
  have hU₀_inf : (U₀ \ {0}).Infinite :=
    (infinite_of_mem_nhds_zero hnd hU₀_nhds).sdiff (finite_singleton 0)
  obtain ⟨A, hA_sub, hA_inf, hA_mul⟩ :=
    exists_infinite_subset_mul_gen_notMem hΛ hU₀_inf fun u ↦ hfin_all (star (u : S))
  obtain ⟨g, hg⟩ := hΛ.isGeneratingSet.nonempty
  have hpre : (· * g) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_mul_const g).continuousAt.preimage_mem_nhds
      (by simpa only [zero_mul] using hU₀_nhds)
  obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre hU₀_nhds
  have hA_diff : A ⊆ U₀ \ V₀ := fun a ha ↦
    ⟨hA_sub ha, fun haV₀ ↦ hA_mul g hg a ha (hV₀_sub haV₀).1⟩
  exact hA_inf ((finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds).subset hA_diff)

/-- Every compact neighborhood `U₀` of `0` in a non-discrete locally compact Hausdorff
semitopological polycyclic monoid `S` has infinite intersection with every nonzero Green
$\mathcal{R}$-class `greenRClass a` (`a ≠ 0`). -/
theorem infinite_inter_greenRClass_of_ne_zero {S : Type u} [InverseMonoidWithZero S]
    [IsPolycyclicMonoid S] [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SeparatelyContinuousMul S] (hnd : ¬ DiscreteTopology S) {U₀ : Set S}
    (hU₀_comp : IsCompact U₀) (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) {a : S} (ha : a ≠ 0) :
    (U₀ ∩ greenRClass a).Infinite := by
  obtain ⟨Λ, hΛ⟩ := IsPolycyclicMonoid.exists_isPolycyclicGeneratingSet (S := S)
  obtain ⟨b, hb_inf⟩ := exists_infinite_greenRClass_inter hnd hU₀_comp hU₀_nhds
  have hb0 : b ≠ 0 := fun hb0 ↦ hb_inf <| by
    rw [hb0, greenRClass_zero]
    exact (finite_singleton (0 : S)).subset inter_subset_right
  obtain ⟨u, hu, hbu, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hb0
  obtain ⟨v, hv, hav, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ ha
  have hu_inf : (U₀ ∩ greenRClass (star u)).Infinite := hbu ▸ hb_inf
  have hpre : ((star v * u) * ·) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_const_mul (star v * u)).continuousAt.preimage_mem_nhds
      (by simpa only [mul_zero] using hU₀_nhds)
  obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre hU₀_nhds
  have hV₀R_inf : (V₀ ∩ greenRClass (star u)).Infinite := by
    intro hfin
    have hsub : U₀ ∩ greenRClass (star u) ⊆ (V₀ ∩ greenRClass (star u)) ∪ (U₀ \ V₀) :=
      fun x ⟨hxU, hxR⟩ ↦
        by_cases (fun hxV : x ∈ V₀ ↦ Or.inl ⟨hxV, hxR⟩) (fun hxV ↦ Or.inr ⟨hxU, hxV⟩)
    exact hu_inf ((hfin.union (finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds)).subset
      hsub)
  have hinj : InjOn ((star v * u) * ·) (greenRClass (star u)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [greenRClass_star_pos hΛ hu] at hx₁ hx₂
    obtain ⟨w₁, _, rfl⟩ := hx₁
    obtain ⟨w₂, _, rfl⟩ := hx₂
    dsimp only at heq ⊢
    have hleft : ∀ w : S, (star u * v) * ((star v * u) * (star u * w)) = star u * w := fun w ↦ by
      calc (star u * v) * ((star v * u) * (star u * w))
          = star u * (v * star v) * (u * star u) * w := by simp only [mul_assoc]
        _ = star u * w := by
            rw [mul_star_self_of_mem_posSubmonoid hΛ hv, mul_star_self_of_mem_posSubmonoid hΛ hu,
              mul_one, mul_one]
    rw [← hleft w₁, heq, hleft w₂]
  have himg_sub : ((star v * u) * ·) '' (V₀ ∩ greenRClass (star u)) ⊆ U₀ ∩ greenRClass a := by
    rintro _ ⟨x, ⟨hxV₀, hxR⟩, rfl⟩
    refine ⟨(hV₀_sub hxV₀).1, ?_⟩
    rw [hav, greenRClass_star_pos hΛ hv]
    rw [greenRClass_star_pos hΛ hu] at hxR
    obtain ⟨w, hw, rfl⟩ := hxR
    refine ⟨w, hw, ?_⟩
    calc star v * w = star v * (u * star u) * w := by
          rw [mul_star_self_of_mem_posSubmonoid hΛ hu, mul_one]
      _ = (star v * u) * (star u * w) := by simp only [mul_assoc]
  exact (hV₀R_inf.image (hinj.mono inter_subset_right)).mono himg_sub

/-! ### 3. Cofiniteness in Green's $\mathcal{R}$-Classes and Finite-Rank Compactness -/

/-- If `Λ` is a finite polycyclic generating set of a non-discrete locally compact Hausdorff
semitopological inverse monoid with zero `S`, then for every compact neighborhood `U₀` of `0`,
`greenRClass 1 \ U₀` is finite. -/
theorem finite_greenRClass_one_diff_of_finite {S : Type u} [InverseMonoidWithZero S]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SeparatelyContinuousMul S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) (hΛ_fin : Λ.Finite)
    (hnd : ¬ DiscreteTopology S) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) : (greenRClass (1 : S) \ U₀).Finite := by
  have : IsPolycyclicMonoid S := ⟨⟨Λ, hΛ⟩⟩
  let A : Set S := greenRClass (1 : S) \ U₀
  by_contra hA_not_fin
  have hA_inf : A.Infinite := hA_not_fin
  let A_g : S → Set S := fun g ↦ {a ∈ A | a * g ∈ U₀}
  have hAg_fin : ∀ g ∈ Λ, (A_g g).Finite := by
    intro g hg
    have hpre : (· * star g) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
      (continuous_mul_const (star g)).continuousAt.preimage_mem_nhds
        (by simpa only [zero_mul] using hU₀_nhds)
    obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre hU₀_nhds
    have himg_sub : (· * g) '' A_g g ⊆ U₀ \ V₀ := by
      rintro _ ⟨a, ⟨haA, hagU⟩, rfl⟩
      refine ⟨hagU, fun hagV ↦ haA.2 ?_⟩
      have ha_back : (a * g) * star g ∈ U₀ := (hV₀_sub hagV).1
      rwa [mul_assoc, hΛ.mul_star_self hg, mul_one] at ha_back
    exact (finite_image_iff (mul_right_injective_of_mem hΛ hg).injOn).mp
      ((finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds).subset himg_sub)
  let D : Set S := ⋃ g ∈ Λ, setPrefixes hΛ (A_g g)
  have hD_fin : D.Finite := hΛ_fin.biUnion fun g hg ↦ finite_setPrefixes hΛ (hAg_fin g hg)
  let A_star : Set S := A \ D
  have hstep : ∀ x ∈ A_star, ∀ g ∈ Λ, x * g ∈ A_star := by
    intro x ⟨⟨hxR, hxU⟩, hxD⟩ g hg
    have hx_pos : x ∈ posSubmonoid Λ := (mem_posSubmonoid_iff_greenR_one hΛ).mpr hxR
    have hg_pos : g ∈ posSubmonoid Λ := mem_posSubmonoid_of_mem hg
    have hxg_pos : x * g ∈ posSubmonoid Λ := Submonoid.mul_mem _ hx_pos hg_pos
    have hxg_R : x * g ∈ greenRClass (1 : S) := (mem_posSubmonoid_iff_greenR_one hΛ).mp hxg_pos
    have hxg_notU : x * g ∉ U₀ := fun hxgU ↦ hxD <| mem_biUnion hg <|
      (mem_setPrefixes_iff hΛ).mpr ⟨x, ⟨⟨hxR, hxU⟩, hxgU⟩,
        self_mem_wordPrefixes_of_mem_posSubmonoid hΛ hx_pos⟩
    refine ⟨⟨hxg_R, hxg_notU⟩, fun hxgD ↦ hxD ?_⟩
    obtain ⟨f, hfΛ, hxg_pref⟩ := mem_iUnion₂.mp hxgD
    exact mem_biUnion hfΛ (mem_setPrefixes_of_mul_mem hΛ hx_pos hg_pos hxg_pref)
  have hright_ideal : ∀ w : FreeMonoid Λ, ∀ x ∈ A_star,
      x * (posSubmonoidMulEquiv hΛ w : S) ∈ A_star := by
    intro w
    induction w using FreeMonoid.inductionOn' with
    | one =>
      intro x hx
      simpa only [map_one, OneMemClass.coe_one, mul_one] using hx
    | of_mul g₀ w' ih =>
      intro x hx
      rw [map_mul, MulMemClass.coe_mul, posSubmonoidMulEquiv_of, ← mul_assoc]
      exact ih (x * g₀.1) (hstep x hx g₀.1 g₀.2)
  obtain ⟨u, hu_star⟩ := (hA_inf.sdiff hD_fin).nonempty
  have hpre_u : (u * ·) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_const_mul u).continuousAt.preimage_mem_nhds
      (by simpa only [mul_zero] using hU₀_nhds)
  obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre_u hU₀_nhds
  have hR₁_inf : (U₀ ∩ greenRClass (1 : S)).Infinite :=
    infinite_inter_greenRClass_of_ne_zero hnd hU₀_comp hU₀_nhds hΛ.zero_ne_one.symm
  have hV₀R₁_inf : (V₀ ∩ greenRClass (1 : S)).Infinite := by
    intro hfin
    have hsub : U₀ ∩ greenRClass (1 : S) ⊆ (V₀ ∩ greenRClass (1 : S)) ∪ (U₀ \ V₀) :=
      fun x ⟨hxU, hxR⟩ ↦
        by_cases (fun hxV : x ∈ V₀ ↦ Or.inl ⟨hxV, hxR⟩) (fun hxV ↦ Or.inr ⟨hxU, hxV⟩)
    exact hR₁_inf
      ((hfin.union (finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds)).subset hsub)
  obtain ⟨c, hcV₀, hcR₁⟩ := hV₀R₁_inf.nonempty
  have hc_pos : c ∈ posSubmonoid Λ := (mem_posSubmonoid_iff_greenR_one hΛ).mpr hcR₁
  let w_c : FreeMonoid Λ := (posSubmonoidMulEquiv hΛ).symm ⟨c, hc_pos⟩
  have huc_star : u * c ∈ A_star := by
    simpa only [w_c, MulEquiv.apply_symm_apply] using hright_ideal w_c u hu_star
  exact huc_star.1.2 (hV₀_sub hcV₀).1

/-- If `Λ` is a finite polycyclic generating set of a non-discrete locally compact Hausdorff
semitopological inverse monoid with zero `S`, then for every compact neighborhood `U₀` of `0` and
every `x : S`, `greenRClass x \ U₀` is finite. -/
theorem finite_greenRClass_diff_of_finite {S : Type u} [InverseMonoidWithZero S]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SeparatelyContinuousMul S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) (hΛ_fin : Λ.Finite)
    (hnd : ¬ DiscreteTopology S) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) (x : S) : (greenRClass x \ U₀).Finite := by
  have : IsPolycyclicMonoid S := ⟨⟨Λ, hΛ⟩⟩
  by_cases hx : x = 0
  · rw [hx, greenRClass_zero]
    exact (finite_singleton (0 : S)).sdiff
  · obtain ⟨u, hu, hxu, -⟩ := exists_mem_posSubmonoid_greenRClass_eq hΛ hx
    have hpre : (star u * ·) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
      (continuous_const_mul (star u)).continuousAt.preimage_mem_nhds
        (by simpa only [mul_zero] using hU₀_nhds)
    obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre hU₀_nhds
    have hR₁_diff_V₀ : (greenRClass (1 : S) \ V₀).Finite := by
      have hsub : greenRClass (1 : S) \ V₀ ⊆ (greenRClass (1 : S) \ U₀) ∪ (U₀ \ V₀) :=
        fun y ⟨hyR, hyV⟩ ↦
          by_cases (fun hyU : y ∈ U₀ ↦ Or.inr ⟨hyU, hyV⟩) (fun hyU ↦ Or.inl ⟨hyR, hyU⟩)
      exact ((finite_greenRClass_one_diff_of_finite hΛ hΛ_fin hnd hU₀_comp hU₀_nhds).union
        (finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds)).subset hsub
    have himg_sub : greenRClass x \ U₀ ⊆ (star u * ·) '' (greenRClass (1 : S) \ V₀) := by
      rintro z ⟨hzR, hzU⟩
      rw [hxu, greenRClass_star_pos hΛ hu, ← greenRClass_one_eq_posSubmonoid hΛ] at hzR
      obtain ⟨y, hyR₁, rfl⟩ := hzR
      exact ⟨y, ⟨hyR₁, fun hyV₀ ↦ hzU (hV₀_sub hyV₀).1⟩, rfl⟩
    exact (hR₁_diff_V₀.image (star u * ·)).subset himg_sub

/-- If `Λ` is a finite polycyclic generating set of a non-discrete locally compact Hausdorff
semitopological inverse monoid with zero `S`, then the complement `U₀ᶜ` of every compact
neighborhood `U₀` of `0` is finite. -/
theorem finite_compl_of_finite {S : Type u} [InverseMonoidWithZero S]
    [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SeparatelyContinuousMul S]
    {Λ : Set S} (hΛ : IsPolycyclicGeneratingSet Λ) (hΛ_fin : Λ.Finite)
    (hnd : ¬ DiscreteTopology S) {U₀ : Set S} (hU₀_comp : IsCompact U₀)
    (hU₀_nhds : U₀ ∈ 𝓝 (0 : S)) : U₀ᶜ.Finite := by
  have : IsPolycyclicMonoid S := ⟨⟨Λ, hΛ⟩⟩
  by_contra hcompl_not_fin
  have hcompl_inf : (U₀ᶜ \ {0}).Infinite :=
    (show U₀ᶜ.Infinite from hcompl_not_fin).sdiff (finite_singleton 0)
  have hfin_each : ∀ u : posSubmonoid Λ, (greenRClass (star (u : S)) ∩ U₀ᶜ).Finite := fun u ↦
    finite_greenRClass_diff_of_finite hΛ hΛ_fin hnd hU₀_comp hU₀_nhds (star (u : S))
  obtain ⟨C, hC_sub, hC_inf, hC_mul⟩ :=
    exists_infinite_subset_mul_gen_notMem hΛ hcompl_inf hfin_each
  obtain ⟨g, hg⟩ := hΛ.isGeneratingSet.nonempty
  have hpre : (· * star g) ⁻¹' U₀ ∈ 𝓝 (0 : S) :=
    (continuous_mul_const (star g)).continuousAt.preimage_mem_nhds
      (by simpa only [zero_mul] using hU₀_nhds)
  obtain ⟨V₀, hV₀_nhds, -, hV₀_sub⟩ := exists_compact_nhds_zero_subset hpre hU₀_nhds
  have himg_sub : (· * g) '' C ⊆ U₀ \ V₀ := by
    rintro _ ⟨c, hcC, rfl⟩
    refine ⟨notMem_compl_iff.mp (hC_mul g hg c hcC), fun hcgV₀ ↦ hC_sub hcC ?_⟩
    have hc_back : (c * g) * star g ∈ U₀ := (hV₀_sub hcgV₀).1
    rwa [mul_assoc, hΛ.mul_star_self hg, mul_one] at hc_back
  exact (hC_inf.image (mul_right_injective_of_mem hΛ hg).injOn)
    ((finite_diff_of_isCompact_of_mem_nhds_zero hU₀_comp hV₀_nhds).subset himg_sub)

end Papers.arxiv_1609_02865
