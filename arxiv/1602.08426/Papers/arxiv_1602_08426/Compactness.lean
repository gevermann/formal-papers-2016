module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Makarychev, Yury Makarychev, "A
   Union of Euclidean Metric Spaces is Euclidean", arXiv:1602.08426,
   https://arxiv.org/abs/1602.08426, DOI: https://doi.org/10.19086/da.876. Original paper
   copyright (c) 2016 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1602_08426.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Compactness Reduction for Embeddings into $\ell_2^m$

This module formalizes the finite-to-separable compactness reduction (Section 2.1, Lemma 2.9 of
Konstantin Makarychev and Yury Makarychev, *"A Union of Euclidean Metric Spaces is Euclidean"*,
`arXiv:1602.08426`), proving the two-sided distance-preserving form as well as literal Parts I and
II under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1602_08426.lemma_compactness_two_sided`: two-sided distance-bound compactness
  reduction from finite subsets of a separable metric space to the whole space into `L2Space m`.
* `Papers.arxiv_1602_08426.lemma_compactness_part_one`: literal Lemma 2.9 Part I
  (`Metric.IsBiLipschitzDistortion` version).
* `Papers.arxiv_1602_08426.lemma_compactness_part_two`: literal Lemma 2.9 Part II
  (upper continuous constraints `α`, `β` on `A ∪ B = Set.univ`).

## Source correspondence

* Section 2.1, Lemma 2.9 (`makarychev2016.tex:517-560`) — `lemma_compactness_part_one`,
  `lemma_compactness_part_two`.
* Section 2, Theorem 2.7 (`makarychev2016.tex:421-429`) — `lemma_compactness_two_sided`.
-/

open Filter Function Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1602_08426

public section

private lemma mem_of_clusterPt_map_eventually {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {φ : ι → α} {g : α} {S : Set α} (hS : IsClosed S) (hg : ClusterPt g (Filter.map φ l))
    (hevt : ∀ᶠ i in l, φ i ∈ S) : g ∈ S := by
  have hle : Filter.map φ l ≤ 𝓟 S := le_principal_iff.mpr hevt
  exact hS.closure_eq ▸ (hg.mono hle).mem_closure

private lemma exists_orthonormal_flag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ℕ → E) (hv0 : v 0 = 0) :
    ∀ k : ℕ, ∃ L : List E, L.length ≤ k ∧
      Orthonormal ℝ (fun j : Fin L.length ↦ L[j.1]) ∧
      ∀ i ≤ k, v i ∈ Submodule.span ℝ
        (Set.range fun j : Fin (min i L.length) ↦
          L[j.1]'(lt_of_lt_of_le j.2 (min_le_right i L.length)))
  | 0 => by
    refine ⟨[], le_rfl, ?_, fun i hi ↦ ?_⟩
    · rw [orthonormal_iff_ite]
      intro i
      exact Fin.elim0 i
    · have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rw [hv0]
      exact Submodule.zero_mem _
  | k + 1 => by
    classical
    obtain ⟨L, hL_len, hL_orth, hL_span⟩ := exists_orthonormal_flag v hv0 k
    let u : Fin L.length → E := fun j ↦ L[j.1]
    let U : Submodule ℝ E := Submodule.span ℝ (Set.range u)
    have hU_fin : FiniteDimensional ℝ U :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    have : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
    let p : E := U.starProjection (v (k + 1))
    let w : E := v (k + 1) - p
    by_cases hw : w = 0
    · refine ⟨L, hL_len.trans (Nat.le_succ k), hL_orth, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hik | rfl
      · exact hL_span i (Nat.lt_succ_iff.mp hik)
      · have hv_mem : v (k + 1) ∈ U := by
          have hvp : v (k + 1) = p := sub_eq_zero.mp hw
          rw [hvp]
          exact U.starProjection_apply_mem _
        have hmin : min (k + 1) L.length = L.length :=
          min_eq_right (hL_len.trans (Nat.le_succ k))
        have hsub : Set.range u ⊆
            Set.range (fun j : Fin (min (k + 1) L.length) ↦
              L[j.1]'(lt_of_lt_of_le j.2 (min_le_right (k + 1) L.length))) := by
          rintro _ ⟨j, rfl⟩
          exact ⟨⟨j.1, by omega⟩, rfl⟩
        exact Submodule.span_mono hsub hv_mem
    · let eNew : E := (‖w‖⁻¹) • w
      let L' : List E := L ++ [eNew]
      have hL'_len : L'.length = L.length + 1 := by simp [L']
      have heNew_norm : ‖eNew‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
      have hw_orth : ∀ j : Fin L.length, ⟪L[j.1], w⟫_ℝ = 0 := fun j ↦ by
        have hmem : L[j.1] ∈ U := Submodule.subset_span ⟨j, rfl⟩
        have hwU : w ∈ Uᗮ := U.sub_starProjection_mem_orthogonal _
        exact hwU _ hmem
      have hL'_orth : Orthonormal ℝ (fun j : Fin L'.length ↦ L'[j.1]) := by
        rw [orthonormal_iff_ite]
        intro i j
        by_cases hi : i.1 < L.length <;> by_cases hj : j.1 < L.length
        · have hi' : L'[i.1] = L[i.1] := List.getElem_append_left hi
          have hj' : L'[j.1] = L[j.1] := List.getElem_append_left hj
          rw [hi', hj']
          have h := (orthonormal_iff_ite.mp hL_orth) ⟨i.1, hi⟩ ⟨j.1, hj⟩
          simpa only [Fin.ext_iff] using h
        · have hi' : L'[i.1] = L[i.1] := List.getElem_append_left hi
          have hj_eq : j.1 = L.length := by omega
          have hj' : L'[j.1] = eNew := by simp [L', hj_eq]
          have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp only [hne, ↓reduceIte, hi', hj', eNew, inner_smul_right, hw_orth ⟨i.1, hi⟩,
            mul_zero]
        · have hj' : L'[j.1] = L[j.1] := List.getElem_append_left hj
          have hi_eq : i.1 = L.length := by omega
          have hi' : L'[i.1] = eNew := by simp [L', hi_eq]
          have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
          simp only [hne, ↓reduceIte, hi', hj', eNew, inner_smul_left]
          rw [real_inner_comm, hw_orth ⟨j.1, hj⟩, mul_zero]
        · have hi_eq : i.1 = L.length := by omega
          have hj_eq : j.1 = L.length := by omega
          have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
          have hj' : L'[j.1] = eNew := by simp [L', hj_eq]
          simp only [hij, ↓reduceIte, hj', real_inner_self_eq_norm_sq, heNew_norm, one_pow]
      refine ⟨L', by omega, hL'_orth, fun i hi ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hi with hik | rfl
      · have hik' : i ≤ k := Nat.lt_succ_iff.mp hik
        have hsub : Set.range (fun j : Fin (min i L.length) ↦
            L[j.1]'(lt_of_lt_of_le j.2 (min_le_right i L.length))) ⊆
            Set.range (fun j : Fin (min i L'.length) ↦
              L'[j.1]'(lt_of_lt_of_le j.2 (min_le_right i L'.length))) := by
          rintro _ ⟨j, rfl⟩
          have hjL : j.1 < L.length := lt_of_lt_of_le j.2 (min_le_right i L.length)
          have hjL' : j.1 < min i L'.length := lt_min (lt_of_lt_of_le j.2 (min_le_left _ _))
            (by omega)
          refine ⟨⟨j.1, hjL'⟩, ?_⟩
          exact List.getElem_append_left hjL
        exact Submodule.span_mono hsub (hL_span i hik')
      · have hmin : min (k + 1) L'.length = L'.length := min_eq_right (by omega)
        have hv_eq : v (k + 1) = p + ‖w‖ • eNew := by
          have hsm : ‖w‖ • eNew = w := by
            simp only [eNew, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
          rw [hsm]
          exact (add_sub_cancel p (v (k + 1))).symm
        rw [hv_eq]
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
        · have hpU : p ∈ U := U.starProjection_apply_mem _
          have hsub : Set.range u ⊆
              Set.range (fun j : Fin (min (k + 1) L'.length) ↦
                L'[j.1]'(lt_of_lt_of_le j.2 (min_le_right (k + 1) L'.length))) := by
            rintro _ ⟨j, rfl⟩
            refine ⟨⟨j.1, by rw [hmin]; omega⟩, ?_⟩
            exact List.getElem_append_left j.2
          exact Submodule.span_mono hsub hpU
        · refine ⟨⟨L.length, by rw [hmin]; omega⟩, ?_⟩
          simp [L']

private lemma exists_isometric_flag_map {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : ℕ → Submodule ℝ E) (hV_mono : Monotone V)
    (v : ℕ → E) (k : ℕ) (L : List E)
    (hL_orth : Orthonormal ℝ (fun j : Fin L.length ↦ L[j.1]))
    (hL_span : ∀ i ≤ k, v i ∈ Submodule.span ℝ
      (Set.range fun j : Fin (min i L.length) ↦
        L[j.1]'(lt_of_lt_of_le j.2 (min_le_right i L.length))))
    (f : Fin L.length → E) (hf_orth : Orthonormal ℝ f)
    (hf_mem : ∀ j : Fin L.length, f j ∈ V (j.1 + 1)) :
    ∃ w : Fin (k + 1) → E,
      (∀ i j : Fin (k + 1), dist (w i) (w j) = dist (v i.1) (v j.1)) ∧
      (∀ i : Fin (k + 1), w i ∈ V i.1) := by
  let u : Fin L.length → E := fun j ↦ L[j.1]
  let bu : Module.Basis (Fin L.length) ℝ (Submodule.span ℝ (Set.range u)) :=
    Module.Basis.span hL_orth.linearIndependent
  have hbu_val : ∀ j : Fin L.length, (bu j : E) = u j := fun j ↦ by
    change ((Module.Basis.span hL_orth.linearIndependent j :
      Submodule.span ℝ (Set.range u)) : E) = u j
    rw [Module.Basis.span_apply]
  have hbu_orth : Orthonormal ℝ bu := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(bu i : E), (bu j : E)⟫_ℝ = if i = j then 1 else 0
    rw [hbu_val i, hbu_val j]
    exact (orthonormal_iff_ite.mp hL_orth) i j
  let Tlin : Submodule.span ℝ (Set.range u) →ₗ[ℝ] E := bu.constr ℝ f
  have hTlin_orth : Orthonormal ℝ (Tlin ∘ bu) := by
    have hcomp : Tlin ∘ bu = f := by
      ext j
      simp [Tlin]
    rw [hcomp]
    exact hf_orth
  let T : Submodule.span ℝ (Set.range u) →ₗᵢ[ℝ] E :=
    Tlin.isometryOfOrthonormal hbu_orth hTlin_orth
  have hmemU : ∀ i : Fin (k + 1), v i.1 ∈ Submodule.span ℝ (Set.range u) := fun i ↦ by
    refine Submodule.span_mono ?_ (hL_span i.1 (Nat.lt_succ_iff.mp i.2))
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right i.1 L.length)⟩, rfl⟩
  let w : Fin (k + 1) → E := fun i ↦ T ⟨v i.1, hmemU i⟩
  refine ⟨w, fun i j ↦ ?_, fun i ↦ ?_⟩
  · change dist (T ⟨v i.1, hmemU i⟩) (T ⟨v j.1, hmemU j⟩) = dist (v i.1) (v j.1)
    rw [dist_eq_norm, ← map_sub, T.norm_map, ← dist_eq_norm]
    rfl
  · let S : Submodule ℝ (Submodule.span ℝ (Set.range u)) := Submodule.span ℝ
      (Set.range fun j : Fin (min i.1 L.length) ↦
        (⟨L[j.1]'(lt_of_lt_of_le j.2 (min_le_right i.1 L.length)),
          Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_right i.1 L.length)⟩, rfl⟩⟩ :
          Submodule.span ℝ (Set.range u)))
    have hS_sub : (⟨v i.1, hmemU i⟩ : Submodule.span ℝ (Set.range u)) ∈ S := by
      have hmap : S.map (Submodule.span ℝ (Set.range u)).subtype = Submodule.span ℝ
          (Set.range fun j : Fin (min i.1 L.length) ↦
            L[j.1]'(lt_of_lt_of_le j.2 (min_le_right i.1 L.length))) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      have hvin : (Submodule.span ℝ (Set.range u)).subtype ⟨v i.1, hmemU i⟩ ∈
          S.map (Submodule.span ℝ (Set.range u)).subtype := by
        rw [hmap]
        exact hL_span i.1 (Nat.lt_succ_iff.mp i.2)
      rcases hvin with ⟨y, hy, hy_eq⟩
      have hyeq : y = ⟨v i.1, hmemU i⟩ := Subtype.ext hy_eq
      exact hyeq ▸ hy
    have hT_map : S.map T.toLinearMap ≤ V i.1 := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have hjL : j.1 < L.length := lt_of_lt_of_le j.2 (min_le_right i.1 L.length)
      have hji : j.1 + 1 ≤ i.1 := lt_of_lt_of_le j.2 (min_le_left i.1 L.length)
      have hbu_eq : (⟨L[j.1]'hjL, Submodule.subset_span ⟨⟨j.1, hjL⟩, rfl⟩⟩ :
          Submodule.span ℝ (Set.range u)) = bu ⟨j.1, hjL⟩ := by
        ext
        exact (hbu_val ⟨j.1, hjL⟩).symm
      have hTeq : T.toLinearMap ⟨L[j.1]'hjL, Submodule.subset_span ⟨⟨j.1, hjL⟩, rfl⟩⟩ =
          f ⟨j.1, hjL⟩ := by
        rw [hbu_eq]
        change Tlin (bu ⟨j.1, hjL⟩) = f ⟨j.1, hjL⟩
        simp [Tlin]
      rw [hTeq]
      exact hV_mono hji (hf_mem ⟨j.1, hjL⟩)
    exact hT_map (Submodule.mem_map_of_mem hS_sub)

private noncomputable def finSubspace (n i : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin (min i n) ↦
    EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1, lt_of_lt_of_le j.2 (min_le_right i n)⟩)

private lemma finSubspace_mono (n : ℕ) : Monotone (finSubspace n) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_min hab le_rfl)⟩, rfl⟩

private lemma finSubspace_finiteDimensional (n i : ℕ) :
    FiniteDimensional ℝ (finSubspace n i) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma exists_flag_map_euclideanSpace (n : ℕ)
    (v : ℕ → EuclideanSpace ℝ (Fin n)) (hv0 : v 0 = 0) (k : ℕ) :
    ∃ w : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
      w 0 = 0 ∧
      (∀ i j : Fin (k + 1), dist (w i) (w j) = dist (v i.1) (v j.1)) ∧
      (∀ i : Fin (k + 1), w i ∈ finSubspace n i.1) := by
  obtain ⟨L, _, hL_orth, hL_span⟩ := exists_orthonormal_flag v hv0 k
  have hL_le : L.length ≤ n := by
    have hcard := hL_orth.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  let f : Fin L.length → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ ⟨j.1, lt_of_lt_of_le j.2 hL_le⟩
  have hf_orth : Orthonormal ℝ f :=
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp _ fun a b h ↦ by
      simpa [Fin.ext_iff] using h
  have hf_mem : ∀ j : Fin L.length, f j ∈ finSubspace n (j.1 + 1) := fun j ↦ by
    have hjn : j.1 < n := lt_of_lt_of_le j.2 hL_le
    refine Submodule.subset_span ?_
    exact ⟨⟨j.1, lt_min (Nat.lt_succ_self j.1) hjn⟩, rfl⟩
  obtain ⟨w, hdist, hwmem⟩ := exists_isometric_flag_map (finSubspace n) (finSubspace_mono n)
    v k L hL_orth hL_span f hf_orth hf_mem
  have hw0 : w 0 = 0 := by
    have hV0 : finSubspace n 0 = ⊥ := by
      simp [finSubspace, Set.range_eq_empty]
    have hmem0 : w 0 ∈ finSubspace n 0 := hwmem 0
    rwa [hV0, Submodule.mem_bot] at hmem0
  exact ⟨w, hw0, hdist, hwmem⟩

private lemma lp_single_one_orthonormal :
    Orthonormal ℝ (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  rw [lp.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · have hij : i ≠ j := fun h' ↦ h h'.symm
    simp [hij]

private noncomputable def lpSubspace (i : ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ (Set.range fun j : Fin i ↦
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ))

private lemma lpSubspace_mono : Monotone lpSubspace := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨j.1, lt_of_lt_of_le j.2 hab⟩, rfl⟩

private lemma lpSubspace_finiteDimensional (i : ℕ) :
    FiniteDimensional ℝ (lpSubspace i) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma exists_flag_map_lp
    (v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (hv0 : v 0 = 0) (k : ℕ) :
    ∃ w : Fin (k + 1) → lp (fun _ : ℕ ↦ ℝ) 2,
      w 0 = 0 ∧
      (∀ i j : Fin (k + 1), dist (w i) (w j) = dist (v i.1) (v j.1)) ∧
      (∀ i : Fin (k + 1), w i ∈ lpSubspace i.1) := by
  obtain ⟨L, _, hL_orth, hL_span⟩ := exists_orthonormal_flag v hv0 k
  let f : Fin L.length → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun j ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 j.1 (1 : ℝ)
  have hf_orth : Orthonormal ℝ f :=
    lp_single_one_orthonormal.comp _ fun a b h ↦ by simpa [Fin.ext_iff] using h
  have hf_mem : ∀ j : Fin L.length, f j ∈ lpSubspace (j.1 + 1) := fun j ↦
    Submodule.subset_span ⟨⟨j.1, Nat.lt_succ_self j.1⟩, rfl⟩
  obtain ⟨w, hdist, hwmem⟩ := exists_isometric_flag_map lpSubspace lpSubspace_mono
    v k L hL_orth hL_span f hf_orth hf_mem
  have hw0 : w 0 = 0 := by
    have hV0 : lpSubspace 0 = ⊥ := by
      simp [lpSubspace, Set.range_eq_empty]
    have hmem0 : w 0 ∈ lpSubspace 0 := hwmem 0
    rwa [hV0, Submodule.mem_bot] at hmem0
  exact ⟨w, hw0, hdist, hwmem⟩

private lemma compactness_dense_core_hilbert {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : ℝ) (hD : 0 ≤ D) {A B : Set X}
    {α_lo α_hi : A × A → ℝ} {β_lo β_hi : B × B → ℝ}
    (hα_lo : Continuous α_lo) (hα_hi : Continuous α_hi)
    (hβ_lo : Continuous β_lo) (hβ_hi : Continuous β_hi)
    (s : ℕ → X) (hs_dense : DenseRange s)
    (hsA : Dense (((↑) : A → X) ⁻¹' Set.range s))
    (hsB : Dense (((↑) : B → X) ⁻¹' Set.range s))
    (V : ℕ → Submodule ℝ E) (hV_fin : ∀ i, FiniteDimensional ℝ (V i))
    (hflag : ∀ (v : ℕ → E), v 0 = 0 → ∀ k : ℕ, ∃ w : Fin (k + 1) → E,
      w 0 = 0 ∧
      (∀ i j : Fin (k + 1), dist (w i) (w j) = dist (v i.1) (v j.1)) ∧
      (∀ i : Fin (k + 1), w i ∈ V i.1))
    (hfin : ∀ Y : Finset X, ∃ f : Y → E,
      IsNonContracting f ∧
      (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
        α_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ α_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
        β_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ β_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩))) :
    ∃ f : X → E,
      IsNonContracting f ∧
      (∀ x y : X, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ a₁ a₂ : A, α_lo (a₁, a₂) ≤ dist (f a₁.1) (f a₂.1) ∧
        dist (f a₁.1) (f a₂.1) ≤ α_hi (a₁, a₂)) ∧
      (∀ b₁ b₂ : B, β_lo (b₁, b₂) ≤ dist (f b₁.1) (f b₂.1) ∧
        dist (f b₁.1) (f b₂.1) ≤ β_hi (b₁, b₂)) := by
  classical
  let Yk : ℕ → Finset X := fun k ↦ (Finset.range (k + 1)).image s
  have hs_mem : ∀ k i : ℕ, i ≤ k → s i ∈ Yk k := fun k i hi ↦
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  choose fk hfk_nc hfk_lip hfk_A hfk_B using fun k ↦ hfin (Yk k)
  let vk : ℕ → ℕ → E := fun k i ↦
    if hi : i ≤ k then
      fk k ⟨s i, hs_mem k i hi⟩ - fk k ⟨s 0, hs_mem k 0 (Nat.zero_le k)⟩
    else 0
  have hvk0 : ∀ k : ℕ, vk k 0 = 0 := fun k ↦ by
    simp [vk]
  choose wk hwk0 hwk_dist hwk_mem using fun k ↦ hflag (vk k) (hvk0 k) k
  let φ : ℕ → ℕ → E := fun k i ↦ if hi : i ≤ k then wk k ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  let Bset : ℕ → Set E := fun i ↦ {y : E | y ∈ V i ∧ ‖y‖ ≤ D * dist (s i) (s 0)}
  have hB_compact : ∀ i : ℕ, IsCompact (Bset i) := fun i ↦ by
    have := hV_fin i
    have : ProperSpace (V i) := FiniteDimensional.proper ℝ (V i)
    have hcb : IsCompact (Metric.closedBall (0 : V i) (D * dist (s i) (s 0))) :=
      isCompact_closedBall _ _
    have himg : Subtype.val '' Metric.closedBall (0 : V i) (D * dist (s i) (s 0)) = Bset i := by
      ext y
      simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Bset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z, hz⟩, hznorm, rfl⟩
        exact ⟨hz, hznorm⟩
      · rintro ⟨hy, hynorm⟩
        exact ⟨⟨y, hy⟩, hynorm, rfl⟩
    rw [← himg]
    exact hcb.image continuous_subtype_val
  let K : Set (ℕ → E) := Set.univ.pi Bset
  have hK_compact : IsCompact K := isCompact_univ_pi hB_compact
  have hφ_mem : ∀ k : ℕ, φ k ∈ K := fun k i _ ↦ by
    by_cases hi : i ≤ k
    · simp only [φ, hi, ↓reduceDIte, Bset, Set.mem_ofPred_eq]
      refine ⟨hwk_mem k ⟨i, Nat.lt_succ_of_le hi⟩, ?_⟩
      have hdist0 : dist (wk k ⟨i, Nat.lt_succ_of_le hi⟩) (wk k 0) = dist (vk k i) (vk k 0) :=
        hwk_dist k ⟨i, Nat.lt_succ_of_le hi⟩ 0
      rw [hwk0 k, hvk0 k, dist_zero_right] at hdist0
      rw [hdist0, dist_zero_right]
      simp only [vk, hi, ↓reduceDIte]
      rw [← dist_eq_norm]
      exact hfk_lip k ⟨s i, hs_mem k i hi⟩ ⟨s 0, hs_mem k 0 (Nat.zero_le k)⟩
    · simp only [φ, hi, ↓reduceDIte, Bset, Set.mem_ofPred_eq]
      exact ⟨(V i).zero_mem, by rw [norm_zero]; exact mul_nonneg hD dist_nonneg⟩
  have hle : Filter.map φ atTop ≤ 𝓟 K :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hφ_mem))
  obtain ⟨g_lim, -, hg_lim⟩ := hK_compact.exists_clusterPt hle
  have hφ_dist_eq : ∀ (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k),
      dist (φ k i) (φ k j) = dist (fk k ⟨s i, hs_mem k i hi⟩)
        (fk k ⟨s j, hs_mem k j hj⟩) := fun k i j hi hj ↦ by
    simp only [φ, hi, hj, ↓reduceDIte]
    rw [hwk_dist k ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩]
    simp only [vk, hi, hj, ↓reduceDIte, dist_sub_right]
  have hglim_bounds : ∀ i j : ℕ,
      dist (s i) (s j) ≤ dist (g_lim i) (g_lim j) ∧
      dist (g_lim i) (g_lim j) ≤ D * dist (s i) (s j) := fun i j ↦ by
    let S : Set (ℕ → E) :=
      {ψ | dist (s i) (s j) ≤ dist (ψ i) (ψ j) ∧ dist (ψ i) (ψ j) ≤ D * dist (s i) (s j)}
    have hcont : Continuous (fun ψ : ℕ → E ↦ dist (ψ i) (ψ j)) :=
      (continuous_apply i).dist (continuous_apply j)
    have hS : IsClosed S :=
      (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hevt : ∀ᶠ k in atTop, φ k ∈ S := by
      refine Filter.eventually_atTop.mpr ⟨max i j, fun k hk ↦ ?_⟩
      have hi : i ≤ k := (le_max_left i j).trans hk
      have hj : j ≤ k := (le_max_right i j).trans hk
      simp only [S, Set.mem_ofPred_eq, hφ_dist_eq k i j hi hj]
      refine ⟨?_, ?_⟩
      · exact isNonContracting_iff.mp (hfk_nc k) ⟨s i, hs_mem k i hi⟩ ⟨s j, hs_mem k j hj⟩
      · exact hfk_lip k ⟨s i, hs_mem k i hi⟩ ⟨s j, hs_mem k j hj⟩
    exact mem_of_clusterPt_map_eventually hS hg_lim hevt
  have hglim_A : ∀ i j : ℕ, ∀ hi : s i ∈ A, ∀ hj : s j ∈ A,
      α_lo (⟨s i, hi⟩, ⟨s j, hj⟩) ≤ dist (g_lim i) (g_lim j) ∧
        dist (g_lim i) (g_lim j) ≤ α_hi (⟨s i, hi⟩, ⟨s j, hj⟩) := fun i j hi hj ↦ by
    let S : Set (ℕ → E) :=
      {ψ | α_lo (⟨s i, hi⟩, ⟨s j, hj⟩) ≤ dist (ψ i) (ψ j) ∧
        dist (ψ i) (ψ j) ≤ α_hi (⟨s i, hi⟩, ⟨s j, hj⟩)}
    have hcont : Continuous (fun ψ : ℕ → E ↦ dist (ψ i) (ψ j)) :=
      (continuous_apply i).dist (continuous_apply j)
    have hS : IsClosed S :=
      (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hevt : ∀ᶠ k in atTop, φ k ∈ S := by
      refine Filter.eventually_atTop.mpr ⟨max i j, fun k hk ↦ ?_⟩
      have hik : i ≤ k := (le_max_left i j).trans hk
      have hjk : j ≤ k := (le_max_right i j).trans hk
      simp only [S, Set.mem_ofPred_eq, hφ_dist_eq k i j hik hjk]
      exact hfk_A k ⟨s i, hs_mem k i hik⟩ ⟨s j, hs_mem k j hjk⟩ hi hj
    exact mem_of_clusterPt_map_eventually hS hg_lim hevt
  have hglim_B : ∀ i j : ℕ, ∀ hi : s i ∈ B, ∀ hj : s j ∈ B,
      β_lo (⟨s i, hi⟩, ⟨s j, hj⟩) ≤ dist (g_lim i) (g_lim j) ∧
        dist (g_lim i) (g_lim j) ≤ β_hi (⟨s i, hi⟩, ⟨s j, hj⟩) := fun i j hi hj ↦ by
    let S : Set (ℕ → E) :=
      {ψ | β_lo (⟨s i, hi⟩, ⟨s j, hj⟩) ≤ dist (ψ i) (ψ j) ∧
        dist (ψ i) (ψ j) ≤ β_hi (⟨s i, hi⟩, ⟨s j, hj⟩)}
    have hcont : Continuous (fun ψ : ℕ → E ↦ dist (ψ i) (ψ j)) :=
      (continuous_apply i).dist (continuous_apply j)
    have hS : IsClosed S :=
      (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
    have hevt : ∀ᶠ k in atTop, φ k ∈ S := by
      refine Filter.eventually_atTop.mpr ⟨max i j, fun k hk ↦ ?_⟩
      have hik : i ≤ k := (le_max_left i j).trans hk
      have hjk : j ≤ k := (le_max_right i j).trans hk
      simp only [S, Set.mem_ofPred_eq, hφ_dist_eq k i j hik hjk]
      exact hfk_B k ⟨s i, hs_mem k i hik⟩ ⟨s j, hs_mem k j hjk⟩ hi hj
    exact mem_of_clusterPt_map_eventually hS hg_lim hevt
  have hglim_wd : ∀ i j : ℕ, s i = s j → g_lim i = g_lim j := fun i j hij ↦ by
    have hle0 : dist (g_lim i) (g_lim j) ≤ 0 := by
      calc dist (g_lim i) (g_lim j) ≤ D * dist (s i) (s j) := (hglim_bounds i j).2
        _ = 0 := by simp [hij]
    exact dist_le_zero.mp hle0
  let R : Set X := Set.range s
  let g₀ : R → E := fun x ↦ g_lim (Classical.choose x.2)
  have hg₀_eq : ∀ i : ℕ, g₀ ⟨s i, ⟨i, rfl⟩⟩ = g_lim i := fun i ↦
    hglim_wd _ i (Classical.choose_spec (⟨i, rfl⟩ : s i ∈ R))
  have hg₀_lip : LipschitzWith D.toNNReal g₀ := by
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨x, i, rfl⟩ ⟨y, j, rfl⟩
    rw [hg₀_eq i, hg₀_eq j, Real.coe_toNNReal D hD]
    exact (hglim_bounds i j).2
  have hg₀_uc : UniformContinuous g₀ := hg₀_lip.uniformContinuous
  have hs_dense' : Dense R := hs_dense
  let g : X → E := hs_dense'.extend g₀
  have hg_cont : Continuous g := (hs_dense'.uniformContinuous_extend hg₀_uc).continuous
  have hg_s : ∀ i : ℕ, g (s i) = g_lim i := fun i ↦ by
    have hext := hs_dense'.extend_of_ind hg₀_uc ⟨s i, ⟨i, rfl⟩⟩
    exact hext.trans (hg₀_eq i)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [isNonContracting_iff]
    intro x y
    let S : Set (X × X) := {p | dist p.1 p.2 ≤ dist (g p.1) (g p.2)}
    have hS : IsClosed S :=
      isClosed_le continuous_dist ((hg_cont.comp continuous_fst).dist (hg_cont.comp continuous_snd))
    have hsub : R ×ˢ R ⊆ S := by
      rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      simp only [S, Set.mem_ofPred_eq, hg_s i, hg_s j]
      exact (hglim_bounds i j).1
    have huniv : Set.univ ⊆ S := by
      rw [← (hs_dense'.prod hs_dense').closure_eq]
      exact (closure_mono hsub).trans_eq hS.closure_eq
    exact huniv (Set.mem_univ (x, y))
  · intro x y
    let S : Set (X × X) := {p | dist (g p.1) (g p.2) ≤ D * dist p.1 p.2}
    have hS : IsClosed S :=
      isClosed_le ((hg_cont.comp continuous_fst).dist (hg_cont.comp continuous_snd))
        (continuous_const.mul continuous_dist)
    have hsub : R ×ˢ R ⊆ S := by
      rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
      simp only [S, Set.mem_ofPred_eq, hg_s i, hg_s j]
      exact (hglim_bounds i j).2
    have huniv : Set.univ ⊆ S := by
      rw [← (hs_dense'.prod hs_dense').closure_eq]
      exact (closure_mono hsub).trans_eq hS.closure_eq
    exact huniv (Set.mem_univ (x, y))
  · intro a₁ a₂
    let D_A : Set A := ((↑) : A → X) ⁻¹' R
    let S : Set (A × A) :=
      {p | α_lo p ≤ dist (g p.1.1) (g p.2.1) ∧ dist (g p.1.1) (g p.2.1) ≤ α_hi p}
    have hdist_cont : Continuous (fun p : A × A ↦ dist (g p.1.1) (g p.2.1)) :=
      (hg_cont.comp (continuous_subtype_val.comp continuous_fst)).dist
        (hg_cont.comp (continuous_subtype_val.comp continuous_snd))
    have hS : IsClosed S :=
      (isClosed_le hα_lo hdist_cont).inter (isClosed_le hdist_cont hα_hi)
    have hsub : D_A ×ˢ D_A ⊆ S := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨i, hi_eq⟩, ⟨j, hj_eq⟩⟩
      change s i = x at hi_eq
      change s j = y at hj_eq
      subst hi_eq hj_eq
      simp only [S, Set.mem_ofPred_eq, hg_s i, hg_s j]
      exact hglim_A i j hx hy
    have huniv : Set.univ ⊆ S := by
      rw [← (hsA.prod hsA).closure_eq]
      exact (closure_mono hsub).trans_eq hS.closure_eq
    exact huniv (Set.mem_univ (a₁, a₂))
  · intro b₁ b₂
    let D_B : Set B := ((↑) : B → X) ⁻¹' R
    let S : Set (B × B) :=
      {p | β_lo p ≤ dist (g p.1.1) (g p.2.1) ∧ dist (g p.1.1) (g p.2.1) ≤ β_hi p}
    have hdist_cont : Continuous (fun p : B × B ↦ dist (g p.1.1) (g p.2.1)) :=
      (hg_cont.comp (continuous_subtype_val.comp continuous_fst)).dist
        (hg_cont.comp (continuous_subtype_val.comp continuous_snd))
    have hS : IsClosed S :=
      (isClosed_le hβ_lo hdist_cont).inter (isClosed_le hdist_cont hβ_hi)
    have hsub : D_B ×ˢ D_B ⊆ S := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨i, hi_eq⟩, ⟨j, hj_eq⟩⟩
      change s i = x at hi_eq
      change s j = y at hj_eq
      subst hi_eq hj_eq
      simp only [S, Set.mem_ofPred_eq, hg_s i, hg_s j]
      exact hglim_B i j hx hy
    have huniv : Set.univ ⊆ S := by
      rw [← (hsB.prod hsB).closure_eq]
      exact (closure_mono hsub).trans_eq hS.closure_eq
    exact huniv (Set.mem_univ (b₁, b₂))

private lemma compactness_dense_core {X : Type*} [MetricSpace X] [Nonempty X]
    (m : ℕ∞) (D : ℝ) {A B : Set X}
    {α_lo α_hi : A × A → ℝ} {β_lo β_hi : B × B → ℝ}
    (hα_lo : Continuous α_lo) (hα_hi : Continuous α_hi)
    (hβ_lo : Continuous β_lo) (hβ_hi : Continuous β_hi)
    (s : ℕ → X) (hs_dense : DenseRange s)
    (hsA : Dense (((↑) : A → X) ⁻¹' Set.range s))
    (hsB : Dense (((↑) : B → X) ⁻¹' Set.range s))
    (hfin : ∀ Y : Finset X, ∃ f : Y → L2Space m,
      IsNonContracting f ∧
      (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
        α_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ α_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
        β_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ β_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩))) :
    ∃ f : X → L2Space m,
      IsNonContracting f ∧
      (∀ x y : X, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ a₁ a₂ : A, α_lo (a₁, a₂) ≤ dist (f a₁.1) (f a₂.1) ∧
        dist (f a₁.1) (f a₂.1) ≤ α_hi (a₁, a₂)) ∧
      (∀ b₁ b₂ : B, β_lo (b₁, b₂) ≤ dist (f b₁.1) (f b₂.1) ∧
        dist (f b₁.1) (f b₂.1) ≤ β_hi (b₁, b₂)) := by
  classical
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨f₀, _, _, hfA, hfB⟩ := hfin {x₀}
    refine ⟨fun _ ↦ f₀ ⟨x₀, Finset.mem_singleton_self x₀⟩, ?_, ?_, ?_, ?_⟩
    · rw [isNonContracting_iff]
      intro x y
      simp [Subsingleton.elim x y]
    · intro x y
      simp [Subsingleton.elim x y]
    · intro a₁ a₂
      have ha₁ : a₁.1 = x₀ := Subsingleton.elim _ _
      have ha₂ : a₂.1 = x₀ := Subsingleton.elim _ _
      have ha₁' : x₀ ∈ A := ha₁ ▸ a₁.2
      have ha₂' : x₀ ∈ A := ha₂ ▸ a₂.2
      have hsub1 : a₁ = ⟨x₀, ha₁'⟩ := Subtype.ext ha₁
      have hsub2 : a₂ = ⟨x₀, ha₂'⟩ := Subtype.ext ha₂
      rw [hsub1, hsub2]
      exact hfA ⟨x₀, Finset.mem_singleton_self x₀⟩ ⟨x₀, Finset.mem_singleton_self x₀⟩ ha₁' ha₂'
    · intro b₁ b₂
      have hb₁ : b₁.1 = x₀ := Subsingleton.elim _ _
      have hb₂ : b₂.1 = x₀ := Subsingleton.elim _ _
      have hb₁' : x₀ ∈ B := hb₁ ▸ b₁.2
      have hb₂' : x₀ ∈ B := hb₂ ▸ b₂.2
      have hsub1 : b₁ = ⟨x₀, hb₁'⟩ := Subtype.ext hb₁
      have hsub2 : b₂ = ⟨x₀, hb₂'⟩ := Subtype.ext hb₂
      rw [hsub1, hsub2]
      exact hfB ⟨x₀, Finset.mem_singleton_self x₀⟩ ⟨x₀, Finset.mem_singleton_self x₀⟩ hb₁' hb₂'
  · have hD : 0 ≤ D := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne X
      obtain ⟨f₀, hnc, hlip, _, _⟩ := hfin {x, y}
      let x' : ({x, y} : Finset X) := ⟨x, by simp⟩
      let y' : ({x, y} : Finset X) := ⟨y, by simp⟩
      have hd : 0 < dist x' y' := dist_pos.mpr (fun h ↦ hxy (congrArg Subtype.val h))
      have hle : dist x' y' ≤ D * dist x' y' :=
        (isNonContracting_iff.mp hnc x' y').trans (hlip x' y')
      have h1 : 1 ≤ D := le_of_mul_le_mul_right (by simpa using hle) hd
      linarith
    cases m with
    | coe n =>
      let e := l2SpaceFinEquiv n
      have hfinE : ∀ Y : Finset X, ∃ f : Y → EuclideanSpace ℝ (Fin n),
          IsNonContracting f ∧
          (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
          (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
            α_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ α_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
          (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
            β_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ β_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) := fun Y ↦ by
        obtain ⟨f, hnc, hlip, hA, hB⟩ := hfin Y
        refine ⟨e ∘ f, ?_, fun x y ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
        · rw [isNonContracting_iff]
          intro x y
          simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using
            isNonContracting_iff.mp hnc x y
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hlip x y
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hA x y hx hy
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hB x y hx hy
      obtain ⟨g, hg_nc, hg_lip, hg_A, hg_B⟩ := compactness_dense_core_hilbert D hD hα_lo hα_hi
        hβ_lo hβ_hi s hs_dense hsA hsB (finSubspace n) (finSubspace_finiteDimensional n)
        (exists_flag_map_euclideanSpace n) hfinE
      refine ⟨e.symm ∘ g, ?_, fun x y ↦ ?_, fun a₁ a₂ ↦ ?_, fun b₁ b₂ ↦ ?_⟩
      · rw [isNonContracting_iff]
        intro x y
        simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using
          isNonContracting_iff.mp hg_nc x y
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_lip x y
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_A a₁ a₂
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_B b₁ b₂
    | top =>
      let e := l2SpaceTopEquiv
      have hfinE : ∀ Y : Finset X, ∃ f : Y → lp (fun _ : ℕ ↦ ℝ) 2,
          IsNonContracting f ∧
          (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
          (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
            α_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ α_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
          (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
            β_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
              dist (f x) (f y) ≤ β_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) := fun Y ↦ by
        obtain ⟨f, hnc, hlip, hA, hB⟩ := hfin Y
        refine ⟨e ∘ f, ?_, fun x y ↦ ?_, fun x y hx hy ↦ ?_, fun x y hx hy ↦ ?_⟩
        · rw [isNonContracting_iff]
          intro x y
          simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using
            isNonContracting_iff.mp hnc x y
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hlip x y
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hA x y hx hy
        · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hB x y hx hy
      obtain ⟨g, hg_nc, hg_lip, hg_A, hg_B⟩ := compactness_dense_core_hilbert D hD hα_lo hα_hi
        hβ_lo hβ_hi s hs_dense hsA hsB lpSubspace lpSubspace_finiteDimensional
        exists_flag_map_lp hfinE
      refine ⟨e.symm ∘ g, ?_, fun x y ↦ ?_, fun a₁ a₂ ↦ ?_, fun b₁ b₂ ↦ ?_⟩
      · rw [isNonContracting_iff]
        intro x y
        simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using
          isNonContracting_iff.mp hg_nc x y
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_lip x y
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_A a₁ a₂
      · simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using hg_B b₁ b₂

private noncomputable def subsetDenseSeq {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (x₀ : X) (S : Set X) : ℕ → X :=
  @dite (ℕ → X) S.Nonempty (Classical.propDecidable _)
    (fun hS ↦
      let _ : Nonempty S := hS.to_subtype
      let _ : TopologicalSpace.SeparableSpace S :=
        (TopologicalSpace.IsSeparable.of_separableSpace S).separableSpace
      fun n ↦ (TopologicalSpace.denseSeq S n).1)
    (fun _ _ ↦ x₀)

private lemma dense_preimage_subsetDenseSeq {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (x₀ : X) (S : Set X) (s : ℕ → X)
    (hs : ∀ n : ℕ, subsetDenseSeq x₀ S n ∈ Set.range s) :
    Dense (((↑) : S → X) ⁻¹' Set.range s) := by
  by_cases hS : S.Nonempty
  · have : Nonempty S := hS.to_subtype
    have : TopologicalSpace.SeparableSpace S :=
      (TopologicalSpace.IsSeparable.of_separableSpace S).separableSpace
    have hsub : Set.range (TopologicalSpace.denseSeq S) ⊆ ((↑) : S → X) ⁻¹' Set.range s := by
      rintro x ⟨n, rfl⟩
      have hmem := hs n
      simp only [subsetDenseSeq, hS, ↓reduceDIte] at hmem
      exact hmem
    exact (TopologicalSpace.denseRange_denseSeq S).mono hsub
  · have : IsEmpty S := ⟨fun a ↦ hS ⟨a.1, a.2⟩⟩
    exact fun a ↦ isEmptyElim a

/-- Two-sided compactness reduction (Lemma 2.9 generalized): if a separable metric space
`X` satisfies uniform finite-subset embeddings into `L2Space m` with two-sided continuous bounds
`α_lo, α_hi` on `A × A` and `β_lo, β_hi` on `B × B`, then there exists a global embedding into
`L2Space m` with the same bounds. -/
theorem lemma_compactness_two_sided
    {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (m : ℕ∞) (D : ℝ) {A B : Set X}
    {α_lo α_hi : A × A → ℝ} {β_lo β_hi : B × B → ℝ}
    (hα_lo : Continuous α_lo) (hα_hi : Continuous α_hi)
    (hβ_lo : Continuous β_lo) (hβ_hi : Continuous β_hi)
    (hfin : ∀ Y : Finset X, ∃ f : Y → L2Space m,
      IsNonContracting f ∧
      (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
        α_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ α_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
        β_lo (⟨x.1, hx⟩, ⟨y.1, hy⟩) ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ β_hi (⟨x.1, hx⟩, ⟨y.1, hy⟩))) :
    ∃ f : X → L2Space m,
      IsNonContracting f ∧
      (∀ x y : X, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ a₁ a₂ : A, α_lo (a₁, a₂) ≤ dist (f a₁.1) (f a₂.1) ∧
        dist (f a₁.1) (f a₂.1) ≤ α_hi (a₁, a₂)) ∧
      (∀ b₁ b₂ : B, β_lo (b₁, b₂) ≤ dist (f b₁.1) (f b₂.1) ∧
        dist (f b₁.1) (f b₂.1) ≤ β_hi (b₁, b₂)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨isEmptyElim, isNonContracting_iff.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      fun a₁ ↦ isEmptyElim a₁.1, fun b₁ ↦ isEmptyElim b₁.1⟩
  · obtain ⟨x₀⟩ := hX
    have : Nonempty X := ⟨x₀⟩
    let sX : ℕ → X := TopologicalSpace.denseSeq X
    let sA : ℕ → X := subsetDenseSeq x₀ A
    let sB : ℕ → X := subsetDenseSeq x₀ B
    let s : ℕ → X := fun n ↦ match n with
      | 0 => x₀
      | k + 1 => match k % 3 with
        | 0 => sX (k / 3)
        | 1 => sA (k / 3)
        | _ => sB (k / 3)
    have hsX : ∀ n : ℕ, s (3 * n + 1) = sX n := fun n ↦ by
      simp [s]
    have hsA_eq : ∀ n : ℕ, s (3 * n + 2) = sA n := fun n ↦ by
      have hm : (3 * n + 1) % 3 = 1 := by omega
      have hd : (3 * n + 1) / 3 = n := by omega
      simp [s, hm, hd]
    have hsB_eq : ∀ n : ℕ, s (3 * n + 3) = sB n := fun n ↦ by
      have hm : (3 * n + 2) % 3 = 2 := by omega
      have hd : (3 * n + 2) / 3 = n := by omega
      simp [s, hm, hd]
    have hs_dense : DenseRange s := by
      refine (TopologicalSpace.denseRange_denseSeq X).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨3 * n + 1, hsX n⟩
    have hsA : Dense (((↑) : A → X) ⁻¹' Set.range s) :=
      dense_preimage_subsetDenseSeq x₀ A s fun n ↦ ⟨3 * n + 2, hsA_eq n⟩
    have hsB : Dense (((↑) : B → X) ⁻¹' Set.range s) :=
      dense_preimage_subsetDenseSeq x₀ B s fun n ↦ ⟨3 * n + 3, hsB_eq n⟩
    exact compactness_dense_core m D hα_lo hα_hi hβ_lo hβ_hi s hs_dense hsA hsB hfin

/-- Compactness reduction, Part I: if every finite subset of a separable metric space `X` embeds
into `L2Space m` with bi-Lipschitz distortion at most `D`, then `X` embeds into `L2Space m` with
bi-Lipschitz distortion at most `D`. -/
theorem lemma_compactness_part_one
    {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (m : ℕ∞) (D : ℝ)
    (hfin : ∀ Y : Finset X, ∃ f : Y → L2Space m, Metric.IsBiLipschitzDistortion D f) :
    ∃ f : X → L2Space m, Metric.IsBiLipschitzDistortion D f := by
  have hfin_norm : ∀ Y : Finset X, ∃ f : Y → L2Space m,
      IsNonContracting f ∧
      (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ (∅ : Set X), ∀ hy : y.1 ∈ (∅ : Set X),
        (0 : ℝ) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 0) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ (∅ : Set X), ∀ hy : y.1 ∈ (∅ : Set X),
        (0 : ℝ) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ 0) := fun Y ↦ by
    obtain ⟨f₀, hf₀⟩ := hfin Y
    obtain ⟨f, hf⟩ := hf₀.exists_normalized
    exact ⟨f, isNonContracting_iff.mpr fun x y ↦ (hf x y).1, fun x y ↦ (hf x y).2,
      fun _ _ hx ↦ False.elim hx, fun _ _ hx ↦ False.elim hx⟩
  obtain ⟨f, hnc, hlip, _, _⟩ := lemma_compactness_two_sided m D
    (A := (∅ : Set X)) (B := (∅ : Set X))
    (α_lo := fun _ ↦ (0 : ℝ)) (α_hi := fun _ ↦ (0 : ℝ))
    (β_lo := fun _ ↦ (0 : ℝ)) (β_hi := fun _ ↦ (0 : ℝ))
    continuous_const continuous_const continuous_const continuous_const hfin_norm
  exact ⟨f, hnc.isBiLipschitzDistortion hlip⟩

/-- Compactness reduction, Part II: if `X = A ∪ B` is a separable metric space and every finite
subset of `X` admits a non-contracting `D`-Lipschitz embedding into `L2Space m` satisfying
continuous upper bounds `α` on `A × A` and `β` on `B × B`, then `X` admits such an embedding. -/
theorem lemma_compactness_part_two
    {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (m : ℕ∞) (D : ℝ) {A B : Set X} (hAB : A ∪ B = Set.univ)
    {α : A × A → ℝ} {β : B × B → ℝ}
    (hα : Continuous α) (hβ : Continuous β)
    (hfin : ∀ Y : Finset X, ∃ f : Y → L2Space m,
      IsNonContracting f ∧
      (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
        dist (f x) (f y) ≤ α (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
      (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
        dist (f x) (f y) ≤ β (⟨x.1, hx⟩, ⟨y.1, hy⟩))) :
    ∃ f : X → L2Space m,
      IsNonContracting f ∧
      (∀ x y : X, dist (f x) (f y) ≤ D * dist x y) ∧
      (∀ a₁ a₂ : A, dist (f a₁.1) (f a₂.1) ≤ α (a₁, a₂)) ∧
      (∀ b₁ b₂ : B, dist (f b₁.1) (f b₂.1) ≤ β (b₁, b₂)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨isEmptyElim, isNonContracting_iff.mpr fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x,
      fun a₁ ↦ isEmptyElim a₁.1, fun b₁ ↦ isEmptyElim b₁.1⟩
  · obtain ⟨x₀⟩ := hX
    have : Nonempty X := ⟨x₀⟩
    let sA : ℕ → X := subsetDenseSeq x₀ A
    let sB : ℕ → X := subsetDenseSeq x₀ B
    let s : ℕ → X := fun n ↦ match n with
      | 0 => x₀
      | k + 1 => if k % 2 = 0 then sA (k / 2) else sB (k / 2)
    have hsA_eq : ∀ n : ℕ, s (2 * n + 1) = sA n := fun n ↦ by
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      simp [s, hm, hd]
    have hsB_eq : ∀ n : ℕ, s (2 * n + 2) = sB n := fun n ↦ by
      have hm : (2 * n + 1) % 2 ≠ 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [s, hd]
    have hsA : Dense (((↑) : A → X) ⁻¹' Set.range s) :=
      dense_preimage_subsetDenseSeq x₀ A s fun n ↦ ⟨2 * n + 1, hsA_eq n⟩
    have hsB : Dense (((↑) : B → X) ⁻¹' Set.range s) :=
      dense_preimage_subsetDenseSeq x₀ B s fun n ↦ ⟨2 * n + 2, hsB_eq n⟩
    have hs_dense : DenseRange s := by
      intro x
      have hxAB : x ∈ A ∪ B := by
        rw [hAB]
        trivial
      rcases hxAB with hxA | hxB
      · have hcl : (⟨x, hxA⟩ : A) ∈ closure (((↑) : A → X) ⁻¹' Set.range s) := hsA ⟨x, hxA⟩
        have himg := image_closure_subset_closure_image continuous_subtype_val
          (Set.mem_image_of_mem Subtype.val hcl)
        exact closure_mono (Set.image_preimage_subset _ _) himg
      · have hcl : (⟨x, hxB⟩ : B) ∈ closure (((↑) : B → X) ⁻¹' Set.range s) := hsB ⟨x, hxB⟩
        have himg := image_closure_subset_closure_image continuous_subtype_val
          (Set.mem_image_of_mem Subtype.val hcl)
        exact closure_mono (Set.image_preimage_subset _ _) himg
    have hfin' : ∀ Y : Finset X, ∃ f : Y → L2Space m,
        IsNonContracting f ∧
        (∀ x y : Y, dist (f x) (f y) ≤ D * dist x y) ∧
        (∀ x y : Y, ∀ hx : x.1 ∈ A, ∀ hy : y.1 ∈ A,
          (0 : ℝ) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ α (⟨x.1, hx⟩, ⟨y.1, hy⟩)) ∧
        (∀ x y : Y, ∀ hx : x.1 ∈ B, ∀ hy : y.1 ∈ B,
          (0 : ℝ) ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ β (⟨x.1, hx⟩, ⟨y.1, hy⟩)) := fun Y ↦ by
      obtain ⟨f, hnc, hlip, hA, hB⟩ := hfin Y
      exact ⟨f, hnc, hlip, fun x y hx hy ↦ ⟨dist_nonneg, hA x y hx hy⟩,
        fun x y hx hy ↦ ⟨dist_nonneg, hB x y hx hy⟩⟩
    obtain ⟨f, hnc, hlip, hfA, hfB⟩ := compactness_dense_core m D
      (α_lo := fun _ ↦ (0 : ℝ)) (α_hi := α) (β_lo := fun _ ↦ (0 : ℝ)) (β_hi := β)
      continuous_const hα continuous_const hβ s hs_dense hsA hsB hfin'
    exact ⟨f, hnc, hlip, fun a₁ a₂ ↦ (hfA a₁ a₂).2, fun b₁ b₂ ↦ (hfB b₁ b₂).2⟩

end

end Papers.arxiv_1602_08426
