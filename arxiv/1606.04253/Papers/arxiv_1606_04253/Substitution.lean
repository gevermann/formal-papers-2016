module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Vladimir Lysikov,
"On degeneration of tensors and algebras", arXiv:1606.04253 (arXiv:1606.04253v1),
https://arxiv.org/abs/1606.04253 (MFCS 2016, LIPIcs vol. 58, pp. 19:1–19:11, 2016,
DOI: 10.4230/LIPIcs.MFCS.2016.19). Copyright © 2016 Markus Bläser and Vladimir Lysikov,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_1606_04253.Degeneration

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Substitution Method for Border Rank

This module formalizes Section 4 of Bläser and Lysikov (`arXiv:1606.04253v1`), establishing the
border-rank substitution method for three-way tensors `T ∈ U^* ⊗ V ⊗ W` via valuation-theoretic
Grassmannian specialization over `RatFunc k`, together with the one-dimensional slice-rank lower
bound (Corollary 4.2).

## Main declarations

* `Papers.arxiv_1606_04253.tensorToLin₁`, `Papers.arxiv_1606_04253.restrictLeft`,
  `Papers.arxiv_1606_04253.IsConciseLeft`, `isConciseLeft_iff_finrank_range_flatten₁`,
  `IsConcise.isConciseLeft`: mode-1 linear map `U →ₗ[k] V ⊗[k] W`, subspace restriction
  `T|_{U'} ∈ (U')^* ⊗ V ⊗ W`, and mode-1 conciseness (`ker (tensorToLin₁ T) = ⊥`).
* `Papers.arxiv_1606_04253.exists_isOpLimitAtZero_range_eq`: discrete-valuation Grassmannian
  specialization over `RatFunc k`, producing for any `d`-dimensional subspace
  `𝒲 ≤ EpsSpace k U` an injective `RatFunc k`-linear parametrization
  `ℱ : EpsSpace k (Fin d → k) →ₗ[RatFunc k] EpsSpace k U` with `range ℱ = 𝒲` and operator limit
  `IsOpLimitAtZero ℱ F₀` onto an injective `k`-linear map `F₀ : (Fin d → k) →ₗ[k] U`.
* `Papers.arxiv_1606_04253.exists_submodule_finrank_eq`,
  `Papers.arxiv_1606_04253.exists_submodule_finrank_eq_borderRank_restrictLeft`,
  `Papers.arxiv_1606_04253.borderRank_ge_sub_add_sInf_restrictLeft`,
  `Papers.arxiv_1606_04253.IsConcise.borderRank_ge_sub_add_sInf_restrictLeft`,
  `Papers.arxiv_1606_04253.borderRank_ge_finrank_range_sub_add_sInf_restrictLeft`: Theorem 4.1
  (border-rank substitution inequality in existence, `sInf`, concise, and unconditional
  rank-adjusted forms).
* `Papers.arxiv_1606_04253.sliceTensor`, `Papers.arxiv_1606_04253.minSliceRank`,
  `Papers.arxiv_1606_04253.minBilinSliceRank`, `minSliceRank_bilinEquivTensor`,
  `minSliceRank_equivTensor3`, `IsEquivalent.minSliceRank_eq`,
  `borderRank_restrictLeft_span_singleton`,
  `Papers.arxiv_1606_04253.borderRank_ge_sub_one_add_minSliceRank`,
  `Papers.arxiv_1606_04253.borderRank_ge_sub_one_add_minSliceRank_of_pos`,
  `Papers.arxiv_1606_04253.borderRank_ge_finrank_range_sub_one_add_minSliceRank`: Corollary 4.2
  (`R̲(T) ≥ dim U - 1 + m(T)`) and invariance of `m(T)`.
* `Papers.arxiv_1606_04253.counterexample_thm4_1_not_conciseLeft`,
  `Papers.arxiv_1606_04253.counterexample_cor4_2_not_conciseLeft`: explicit rank-1
  counterexamples witnessing necessity of mode-1 conciseness.

## Source correspondence

* Section 4 (lines 447–485, Theorem 4.1 on lines 453–476 and Corollary 4.2 on lines 481–484) of
  `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`).

## Formalization Notes

In `20-blaeser-lysikov.tex` (`arXiv:1606.04253v1`), the substitution inequality in Section 4
(Theorem 4.1, lines 453–456, and Corollary 4.2, lines 481–484) requires mode-1 conciseness
(`IsConciseLeft`, i.e., injectivity of `U → V ⊗ W`), since passing to a smaller subspace on
line 459 replaces `dim U` by `rk(T : U → V ⊗ W)` when `T` has a nonzero left kernel
(`counterexample_thm4_1_not_conciseLeft`, `counterexample_cor4_2_not_conciseLeft`). Both the
mode-1-concise formulations and the unconditional rank-adjusted formulations are proved here; see
`README.md` (`## Formalization Notes`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

/-! ### Section 1: Mode-1 linear map, subspace restriction, and mode-1 conciseness -/

section Mode1AndRestriction

section CommRing

variable {k U V W U' V' W' : Type*} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- Mode-1 linear map `U →ₗ[k] V ⊗[k] W` induced by a three-way tensor
`T ∈ U^* ⊗ V ⊗ W`, sending `u ↦ flatten₁ T (eval u)`. -/
def tensorToLin₁ (T : Tensor3 k (Module.Dual k U) V W) : U →ₗ[k] V ⊗[k] W :=
  flatten₁ T ∘ₗ Module.Dual.eval k U

theorem tensorToLin₁_def (T : Tensor3 k (Module.Dual k U) V W) :
    tensorToLin₁ T = flatten₁ T ∘ₗ Module.Dual.eval k U := by rfl

@[simp] theorem tensorToLin₁_zero : tensorToLin₁ (0 : Tensor3 k (Module.Dual k U) V W) = 0 := by
  ext u; simp [tensorToLin₁_def]

@[simp] theorem tensorToLin₁_add (T₁ T₂ : Tensor3 k (Module.Dual k U) V W) :
    tensorToLin₁ (T₁ + T₂) = tensorToLin₁ T₁ + tensorToLin₁ T₂ := by
  ext u; simp [tensorToLin₁_def]

@[simp] theorem tensorToLin₁_smul (c : k) (T : Tensor3 k (Module.Dual k U) V W) :
    tensorToLin₁ (c • T) = c • tensorToLin₁ T := by
  ext u; simp [tensorToLin₁_def]

private lemma tensorToLin₁_sum {ι : Type*} (s : Finset ι)
    (f : ι → Tensor3 k (Module.Dual k U) V W) :
    tensorToLin₁ (∑ i ∈ s, f i) = ∑ i ∈ s, tensorToLin₁ (f i) := by
  ext u; simp [tensorToLin₁_def]

@[simp] theorem tensorToLin₁_pureTensor3 (α : Module.Dual k U) (v : V) (w : W) (u : U) :
    tensorToLin₁ (pureTensor3 α v w) u = α u • (v ⊗ₜ[k] w) := by
  rw [tensorToLin₁_def, LinearMap.comp_apply, flatten₁_pureTensor3, Module.Dual.eval_apply]

theorem tensorToLin₁_mapTensor3_transpose (F₁ : U' →ₗ[k] U) (F₂ : V →ₗ[k] V') (F₃ : W →ₗ[k] W')
    (T : Tensor3 k (Module.Dual k U) V W) (u' : U') :
    tensorToLin₁ (mapTensor3 (Module.Dual.transpose F₁) F₂ F₃ T) u' =
      TensorProduct.map F₂ F₃ (tensorToLin₁ T (F₁ u')) := by
  rw [tensorToLin₁_def, LinearMap.comp_apply, flatten₁_mapTensor3, tensorToLin₁_def,
    LinearMap.comp_apply]
  have hev : Module.Dual.transpose (Module.Dual.transpose F₁) (Module.Dual.eval k U' u') =
      Module.Dual.eval k U (F₁ u') := by ext α; rfl
  rw [hev]

@[simp] theorem matToLin_tensorToLin₁_eval (T : Tensor3 k (Module.Dual k U) (Module.Dual k V) W)
    (u : U) (v : V) :
    matToLin (tensorToLin₁ T u) (Module.Dual.eval k V v) = tensorToBilin T u v := by
  induction T using Tensor3.induction_on with
  | pure α β w =>
    rw [tensorToLin₁_pureTensor3, map_smul, LinearMap.smul_apply, matToLin_tmul,
      Module.Dual.eval_apply, tensorToBilin_pureTensor3, mul_smul]
  | add x y hx hy => simp [hx, hy]

/-- Restriction `T|_{U'} ∈ (U')^* ⊗ V ⊗ W` of `T ∈ U^* ⊗ V ⊗ W` to a submodule `U' ≤ U`. -/
def restrictLeft (T : Tensor3 k (Module.Dual k U) V W) (U' : Submodule k U) :
    Tensor3 k (Module.Dual k U') V W :=
  mapTensor3 (Module.Dual.transpose U'.subtype) LinearMap.id LinearMap.id T

theorem restrictLeft_def (T : Tensor3 k (Module.Dual k U) V W) (U' : Submodule k U) :
    restrictLeft T U' =
      mapTensor3 (Module.Dual.transpose U'.subtype) LinearMap.id LinearMap.id T := by rfl

@[simp] theorem restrictLeft_zero (U' : Submodule k U) :
    restrictLeft (0 : Tensor3 k (Module.Dual k U) V W) U' = 0 := by
  simp [restrictLeft_def]

@[simp] theorem restrictLeft_pureTensor3 (α : Module.Dual k U) (v : V) (w : W)
    (U' : Submodule k U) :
    restrictLeft (pureTensor3 α v w) U' =
      pureTensor3 (Module.Dual.transpose U'.subtype α) v w := by
  rw [restrictLeft_def, mapTensor3_pureTensor3, LinearMap.id_apply, LinearMap.id_apply]

/-- Subspace restriction `restrictLeft T U'` is a tensor restriction (`T|_{U'} ≤ T`). -/
theorem restrictLeft_isRestriction (T : Tensor3 k (Module.Dual k U) V W) (U' : Submodule k U) :
    IsRestriction (restrictLeft T U') T :=
  isRestriction_iff.2 ⟨Module.Dual.transpose U'.subtype, LinearMap.id, LinearMap.id, rfl⟩

@[simp] theorem tensorToLin₁_restrictLeft (T : Tensor3 k (Module.Dual k U) V W)
    (U' : Submodule k U) (u' : U') :
    tensorToLin₁ (restrictLeft T U') u' = tensorToLin₁ T u'.1 := by
  rw [restrictLeft_def, tensorToLin₁_mapTensor3_transpose, TensorProduct.map_id,
    LinearMap.id_apply, Submodule.coe_subtype]

/-- Mode-1 (`U^*`) conciseness of `T ∈ U^* ⊗ V ⊗ W`: the induced linear map `U →ₗ[k] V ⊗[k] W`
has trivial kernel. -/
def IsConciseLeft (T : Tensor3 k (Module.Dual k U) V W) : Prop :=
  LinearMap.ker (tensorToLin₁ T) = ⊥

theorem isConciseLeft_def (T : Tensor3 k (Module.Dual k U) V W) :
    IsConciseLeft T ↔ LinearMap.ker (tensorToLin₁ T) = ⊥ := Iff.rfl

theorem isConciseLeft_iff_injective {T : Tensor3 k (Module.Dual k U) V W} :
    IsConciseLeft T ↔ Function.Injective (tensorToLin₁ T) := LinearMap.ker_eq_bot

@[simp] theorem tensor2Rank_zero : tensor2Rank (0 : V ⊗[k] W) = 0 :=
  Nat.eq_zero_of_le_zero <| tensor2Rank_le_iff.2 ⟨0, 0, by simp⟩

@[simp] theorem tensor2Rank_congr (F₂ : V ≃ₗ[k] V') (F₃ : W ≃ₗ[k] W') (M : V ⊗[k] W) :
    tensor2Rank (TensorProduct.congr F₂ F₃ M) = tensor2Rank M := by
  refine eq_of_forall_ge_iff fun r ↦ ?_
  simp only [tensor2Rank_le_iff]
  refine ⟨fun ⟨v', w', h⟩ ↦ ⟨fun s ↦ F₂.symm (v' s), fun s ↦ F₃.symm (w' s), ?_⟩,
    fun ⟨v, w, h⟩ ↦ ⟨fun s ↦ F₂ (v s), fun s ↦ F₃ (w s), ?_⟩⟩
  · apply (TensorProduct.congr F₂ F₃).injective
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp
  · rw [h, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ rfl

end CommRing

section Field

variable {k U V W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Relating `matToLin (tensorToLin₁ (bilinEquivTensor φ) u)` to `φ u` via double-dual
evaluation. -/
theorem tensorToLin₁_bilinEquivTensor [FiniteDimensional k U] [FiniteDimensional k V]
    (φ : U →ₗ[k] V →ₗ[k] W) (u : U) :
    matToLin (tensorToLin₁ (bilinEquivTensor φ) u) =
      φ u ∘ₗ (Module.evalEquiv k V).symm.toLinearMap := by
  ext Ψ
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective Ψ
  change matToLin (tensorToLin₁ (bilinEquivTensor φ) u) (Module.Dual.eval k V v) =
    (φ u ∘ₗ (Module.evalEquiv k V).symm.toLinearMap) (Module.evalEquiv k V v)
  rw [matToLin_tensorToLin₁_eval, tensorToBilin_bilinEquivTensor, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

@[simp] theorem range_tensorToLin₁ [FiniteDimensional k U]
    (T : Tensor3 k (Module.Dual k U) V W) :
    LinearMap.range (tensorToLin₁ T) = LinearMap.range (flatten₁ T) := by
  rw [tensorToLin₁_def, show Module.Dual.eval k U = (Module.evalEquiv k U).toLinearMap from rfl,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

theorem isConciseLeft_iff_ker_flatten₁_eq_bot [FiniteDimensional k U]
    {T : Tensor3 k (Module.Dual k U) V W} :
    IsConciseLeft T ↔ LinearMap.ker (flatten₁ T) = ⊥ := by
  rw [isConciseLeft_iff_injective, ← LinearMap.ker_eq_bot, tensorToLin₁_def,
    show Module.Dual.eval k U = (Module.evalEquiv k U).toLinearMap from rfl,
    LinearMap.ker_eq_bot, LinearMap.ker_eq_bot]
  refine ⟨fun h Ψ₁ Ψ₂ hΨ ↦ ?_, fun h ↦ h.comp (Module.evalEquiv k U).injective⟩
  obtain ⟨u₁, rfl⟩ := (Module.evalEquiv k U).surjective Ψ₁
  obtain ⟨u₂, rfl⟩ := (Module.evalEquiv k U).surjective Ψ₂
  exact congrArg (Module.evalEquiv k U) (h hΨ)

/-- Over a finite-dimensional `U`, `T` is mode-1 concise iff `dim range(flatten₁ T) = dim U`. -/
theorem isConciseLeft_iff_finrank_range_flatten₁ [FiniteDimensional k U]
    {T : Tensor3 k (Module.Dual k U) V W} :
    IsConciseLeft T ↔
      Module.finrank k (LinearMap.range (flatten₁ T)) = Module.finrank k U := by
  have h := LinearMap.finrank_range_add_finrank_ker (tensorToLin₁ T)
  rw [range_tensorToLin₁] at h
  rw [isConciseLeft_def, ← Submodule.finrank_eq_zero (R := k)]
  omega

theorem isConciseLeft_iff_finrank_range_tensorToLin₁ [FiniteDimensional k U]
    {T : Tensor3 k (Module.Dual k U) V W} :
    IsConciseLeft T ↔
      Module.finrank k (LinearMap.range (tensorToLin₁ T)) = Module.finrank k U := by
  rw [range_tensorToLin₁, isConciseLeft_iff_finrank_range_flatten₁]

/-- Every concise tensor `T ∈ U^* ⊗ V ⊗ W` is mode-1 concise (`IsConciseLeft T`). -/
theorem IsConcise.isConciseLeft {T : Tensor3 k (Module.Dual k U) V W} (hT : IsConcise T) :
    IsConciseLeft T := by
  rw [isConciseLeft_def, Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  obtain ⟨α₀, hα₀⟩ := Module.Projective.exists_dual_eq_one k hu0
  let U₁ : Submodule k (Module.Dual k U) := LinearMap.ker (Module.Dual.eval k U u)
  let p : Module.Dual k U → U₁ := fun α ↦
    ⟨α - α u • α₀, by simp [U₁, LinearMap.mem_ker, hα₀]⟩
  obtain ⟨r, hdecomp⟩ := exists_hasPolyadicDecomp T
  obtain ⟨α, v, w, hdecomp⟩ := (hasPolyadicDecomp_def T r).1 hdecomp
  have hzero : ∑ s : Fin r, α s u • (v s ⊗ₜ[k] w s) = 0 := by
    have h1 : tensorToLin₁ T u = 0 := LinearMap.mem_ker.1 hu
    rw [hdecomp, tensorToLin₁_sum, LinearMap.sum_apply] at h1
    simpa using h1
  have hmem : T ∈ LinearMap.range
      (mapTensor3 U₁.subtype (⊤ : Submodule k V).subtype (⊤ : Submodule k W).subtype) := by
    refine ⟨∑ s : Fin r, pureTensor3 (p (α s)) ⟨v s, trivial⟩ ⟨w s, trivial⟩, ?_⟩
    rw [map_sum, hdecomp]
    have hsplit : ∑ s : Fin r, pureTensor3 (k := k) (α s) (v s) (w s) =
        (∑ s : Fin r, pureTensor3 (k := k) (U₁.subtype (p (α s))) (v s) (w s)) +
          ∑ s : Fin r, pureTensor3 (k := k) (α s u • α₀) (v s) (w s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← pureTensor3_add_left]
      congr 1
      change α s = (α s - α s u • α₀) + α s u • α₀
      abel
    have htail : ∑ s : Fin r, pureTensor3 (k := k) (α s u • α₀) (v s) (w s) =
        (TensorProduct.assoc k (Module.Dual k U) V W).symm
          (α₀ ⊗ₜ[k] ∑ s : Fin r, α s u • (v s ⊗ₜ[k] w s)) := by
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pureTensor3_def, TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rw [hsplit, htail, hzero, TensorProduct.tmul_zero, map_zero, add_zero]
    exact Finset.sum_congr rfl fun s _ ↦ mapTensor3_pureTensor3 _ _ _ _ _ _
  have htop : U₁ = ⊤ := ((isConcise_def T).1 hT U₁ ⊤ ⊤ hmem).1
  have hα₀_mem : α₀ ∈ U₁ := htop ▸ Submodule.mem_top
  exact one_ne_zero (hα₀.symm.trans (LinearMap.mem_ker.1 hα₀_mem))

theorem borderRank_restrictLeft_le (T : Tensor3 k (Module.Dual k U) V W) (U' : Submodule k U) :
    borderRank (restrictLeft T U') ≤ borderRank T :=
  (restrictLeft_isRestriction T U').borderRank_le

/-- Every finite-dimensional `k`-vector space `U` contains a `d`-dimensional subspace whenever
`d ≤ Module.finrank k U`. -/
theorem exists_submodule_finrank_eq [FiniteDimensional k U] {d : ℕ}
    (hd : d ≤ Module.finrank k U) :
    {U' : Submodule k U | Module.finrank k U' = d}.Nonempty := by
  let b := Module.finBasis k U
  let f : Fin d → U := fun i ↦ b (Fin.castLE hd i)
  have hf : LinearIndependent k f := b.linearIndependent.comp _ (Fin.castLE_injective hd)
  refine ⟨Submodule.span k (Set.range f), ?_⟩
  simpa using finrank_span_eq_card hf

end Field

end Mode1AndRestriction

/-! ### Section 2: DVR Grassmannian specialization over `RatFunc k` -/

section DVRGrassmannian

variable {k U : Type*} [Field k] [AddCommGroup U] [Module k U]

private lemma exists_regular_basis_ratFunc {n : ℕ} :
    ∀ (d : ℕ) (𝒲 : Submodule (RatFunc k) (Fin n → RatFunc k)),
      Module.finrank (RatFunc k) 𝒲 = d →
      ∃ w : Fin d → (Fin n → RatFunc k),
        Submodule.span (RatFunc k) (Set.range w) = 𝒲 ∧
        (∀ j i, IsRegularAtZero (w j i)) ∧
        LinearIndependent k (fun j (i : Fin n) ↦ evalAtZero (w j i))
  | 0, 𝒲, h𝒲 => by
    have hbot : 𝒲 = ⊥ := Submodule.finrank_eq_zero.1 h𝒲
    refine ⟨Fin.elim0, ?_, fun j ↦ j.elim0, linearIndependent_empty_type⟩
    simp [hbot]
  | m + 1, 𝒲, h𝒲 => by
    classical
    have hne_bot : 𝒲 ≠ ⊥ := by
      intro h0; rw [h0, finrank_bot] at h𝒲; exact Nat.succ_ne_zero m h𝒲.symm
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ 0
    have hS : S.Nonempty := by
      by_contra hS0
      rw [Finset.not_nonempty_iff_eq_empty] at hS0
      refine hv_ne (funext fun i ↦ by_contra fun hi ↦ ?_)
      have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      rw [hS0] at this; exact Finset.notMem_empty i this
    let ν : Fin n → ℤ := fun i ↦
      if hi : v i ≠ 0 then (exists_X_zpow_mul_unit hi).choose else 0
    obtain ⟨i₀, hi₀S, hmin⟩ := Finset.exists_min_image S ν hS
    have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
    let w₀ : Fin n → RatFunc k := (v i₀)⁻¹ • v
    have hw₀_mem : w₀ ∈ 𝒲 := 𝒲.smul_mem (v i₀)⁻¹ hv_mem
    have hw₀_i₀ : w₀ i₀ = 1 := inv_mul_cancel₀ hvi₀
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ one_ne_zero (hw₀_i₀ ▸ congrFun h0 i₀)
    have hw₀_reg : ∀ i : Fin n, IsRegularAtZero (w₀ i) := fun i ↦ by
      by_cases hi : v i = 0
      · simp [w₀, hi]
      · have hiS : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        have hle : ν i₀ ≤ ν i := hmin i hiS
        have hv₀_spec := (exists_X_zpow_mul_unit hvi₀).choose_spec
        have hvi_spec := (exists_X_zpow_mul_unit hi).choose_spec
        rcases hv₀_spec with ⟨u₀, hvu₀, hu₀_reg, hu₀_ev⟩
        rcases hvi_spec with ⟨ui, hvui, hui_reg, hui_ev⟩
        have hν₀ : (exists_X_zpow_mul_unit hvi₀).choose = ν i₀ := by simp [ν, hvi₀]
        have hνi : (exists_X_zpow_mul_unit hi).choose = ν i := by simp [ν, hi]
        rw [hν₀] at hvu₀; rw [hνi] at hvui
        have hu₀_ne : u₀ ≠ 0 := ne_zero_of_evalAtZero_ne_zero hu₀_ev
        have hw₀_eq : w₀ i =
            (RatFunc.X : RatFunc k) ^ (ν i - ν i₀) * (ui * u₀⁻¹) := by
          change (v i₀)⁻¹ * v i = _
          rw [hvu₀, hvui, mul_inv, ← zpow_neg, zpow_sub₀ RatFunc.X_ne_zero, zpow_neg]
          ring
        have hu_prod_reg : IsRegularAtZero (ui * u₀⁻¹) := hui_reg.mul (hu₀_reg.inv hu₀_ev)
        have hu_prod_ev : evalAtZero (ui * u₀⁻¹) ≠ 0 := by
          rw [evalAtZero_mul hui_reg (hu₀_reg.inv hu₀_ev), evalAtZero_inv hu₀_reg hu₀_ev]
          exact mul_ne_zero hui_ev (inv_ne_zero hu₀_ev)
        rw [hw₀_eq, isRegularAtZero_X_zpow_mul_iff hu_prod_reg hu_prod_ev]
        omega
    let 𝒲' : Submodule (RatFunc k) (Fin n → RatFunc k) :=
      𝒲 ⊓ LinearMap.ker (LinearMap.proj i₀)
    have hsup : Submodule.span (RatFunc k) {w₀} ⊔ 𝒲' = 𝒲 := by
      refine le_antisymm
        (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hw₀_mem) inf_le_left) fun x hx ↦ ?_
      have hx' : x - x i₀ • w₀ ∈ 𝒲' :=
        ⟨𝒲.sub_mem hx (𝒲.smul_mem (x i₀) hw₀_mem), by
          simp [LinearMap.mem_ker, hw₀_i₀]⟩
      have hsplit : x = x i₀ • w₀ + (x - x i₀ • w₀) := by abel
      rw [hsplit]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨x i₀, rfl⟩) hx'
    have hinf : Submodule.span (RatFunc k) {w₀} ⊓ 𝒲' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx₁, _, hx₂⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
      have hc : c = 0 := by simpa [LinearMap.mem_ker, hw₀_i₀] using hx₂
      simp [hc]
    have hdim_𝒲' : Module.finrank (RatFunc k) 𝒲' = m := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (RatFunc k) {w₀}) 𝒲'
      rw [hsup, hinf, h𝒲, finrank_bot, finrank_span_singleton hw₀_ne] at h1
      omega
    obtain ⟨w', hw'_span, hw'_reg, hw'_li⟩ := exists_regular_basis_ratFunc m 𝒲' hdim_𝒲'
    have hw'_i₀ : ∀ j : Fin m, w' j i₀ = 0 := fun j ↦ by
      have hj : w' j ∈ 𝒲' := hw'_span ▸ Submodule.subset_span (Set.mem_range_self j)
      exact LinearMap.mem_ker.1 hj.2
    refine ⟨Fin.cons w₀ w', ?_, fun j ↦ Fin.cases hw₀_reg hw'_reg j, ?_⟩
    · rw [Fin.range_cons, Submodule.span_insert, hw'_span, hsup]
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : g 0 = 0 := by
        have hi₀ := congrFun hg i₀
        rw [Fin.sum_univ_succ] at hi₀
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ,
          hw₀_i₀, evalAtZero_one, hw'_i₀, evalAtZero_zero, smul_eq_mul, mul_one, mul_zero,
          Finset.sum_const_zero, add_zero, Pi.zero_apply] at hi₀
        exact hi₀
      have hg' : ∑ j : Fin m, g j.succ • (fun i ↦ evalAtZero (w' j i)) = 0 := by
        rw [Fin.sum_univ_succ] at hg
        simpa [hg0] using hg
      have hsucc := Fintype.linearIndependent_iff.1 hw'_li (fun j ↦ g j.succ) hg'
      exact fun j ↦ Fin.cases hg0 hsucc j

/-- **DVR Grassmannian Specialization over `RatFunc k`**: for any finite-dimensional `k`-vector
space `U` and `d`-dimensional `RatFunc k`-subspace `𝒲 ≤ EpsSpace k U`, there exist an injective
`RatFunc k`-linear map `ℱ : EpsSpace k (Fin d → k) →ₗ[RatFunc k] EpsSpace k U` and an injective
`k`-linear map `F₀ : (Fin d → k) →ₗ[k] U` such that `LinearMap.range ℱ = 𝒲` and
`IsOpLimitAtZero ℱ F₀`. -/
theorem exists_isOpLimitAtZero_range_eq [FiniteDimensional k U] {d : ℕ}
    (𝒲 : Submodule (RatFunc k) (EpsSpace k U)) (h𝒲 : Module.finrank (RatFunc k) 𝒲 = d) :
    ∃ (ℱ : EpsSpace k (Fin d → k) →ₗ[RatFunc k] EpsSpace k U) (F₀ : (Fin d → k) →ₗ[k] U),
      Function.Injective ℱ ∧ Function.Injective F₀ ∧
        LinearMap.range ℱ = 𝒲 ∧ IsOpLimitAtZero ℱ F₀ := by
  classical
  let b := Module.finBasis k U
  let b' := b.baseChange (RatFunc k)
  have : FiniteDimensional (RatFunc k) (EpsSpace k U) := Module.Finite.of_basis b'
  have : FiniteDimensional (RatFunc k) (EpsSpace k (Fin d → k)) :=
    Module.Finite.of_basis ((Pi.basisFun k (Fin d)).baseChange (RatFunc k))
  let 𝒲c : Submodule (RatFunc k) (Fin (Module.finrank k U) → RatFunc k) :=
    𝒲.map b'.equivFun.toLinearMap
  have h𝒲c : Module.finrank (RatFunc k) 𝒲c = d := by
    rw [LinearEquiv.finrank_map_eq b'.equivFun, h𝒲]
  obtain ⟨w, hw_span, hw_reg, hw_li⟩ := exists_regular_basis_ratFunc d 𝒲c h𝒲c
  let x : Fin d → EpsSpace k U := fun j ↦ ∑ i, w j i • toEps k (b i)
  let x₀ : Fin d → U := fun j ↦ ∑ i, evalAtZero (w j i) • b i
  let bd := Pi.basisFun k (Fin d)
  let bd' := bd.baseChange (RatFunc k)
  let ℱ : EpsSpace k (Fin d → k) →ₗ[RatFunc k] EpsSpace k U := bd'.constr (RatFunc k) x
  let F₀ : (Fin d → k) →ₗ[k] U := bd.constr k x₀
  have hx_eq : ∀ j, x j = b'.equivFun.symm (w j) := fun j ↦ by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [b']
  have hrng : LinearMap.range ℱ = 𝒲 := by
    have hrng_span : LinearMap.range ℱ = Submodule.span (RatFunc k) (Set.range x) := by
      refine le_antisymm ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨p, rfl⟩
        rw [← bd'.sum_repr p, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        rw [map_smul, Module.Basis.constr_basis]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
      · rintro _ ⟨j, rfl⟩
        exact ⟨bd' j, Module.Basis.constr_basis bd' (RatFunc k) x j⟩
    rw [hrng_span]
    have hset : Set.range x = b'.equivFun.symm.toLinearMap '' Set.range w := by
      ext z; simp [hx_eq]
    rw [hset, ← Submodule.map_span, hw_span]
    ext z; simp [𝒲c]
  have hℱ_inj : Function.Injective ℱ := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := RatFunc k)]
    have h1 := LinearMap.finrank_range_add_finrank_ker ℱ
    have h2 : Module.finrank (RatFunc k) (EpsSpace k (Fin d → k)) = d := by
      rw [Module.finrank_eq_card_basis bd', Fintype.card_fin]
    rw [hrng, h𝒲, h2] at h1
    omega
  have hx₀_eq : x₀ = b.equivFun.symm ∘ fun j i ↦ evalAtZero (w j i) := by
    ext j : 1; rw [Function.comp_apply, Module.Basis.equivFun_symm_apply]
  have hx₀_li : LinearIndependent k x₀ := by
    rw [hx₀_eq]
    exact hw_li.map' b.equivFun.symm.toLinearMap (LinearEquiv.ker _)
  have hF₀_inj : Function.Injective F₀ := bd.injective_constr_of_linearIndependent hx₀_li
  refine ⟨ℱ, F₀, hℱ_inj, hF₀_inj, hrng, isOpLimitAtZero_iff.2 fun p ↦ ?_⟩
  conv_lhs => rw [← bd.sum_repr p]
  conv_rhs => rw [← bd.sum_repr p]
  simp only [map_sum, map_smul, LinearMap.map_smul_of_tower]
  refine HasLimitAtZero.sum Finset.univ fun j _ ↦ ?_
  refine HasLimitAtZero.smul_scalar (bd.repr p j) ?_
  have hbd : toEps k (bd j) = bd' j := by simp [bd']
  rw [hbd, Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact (hasLimitAtZero_basis_sum_iff b).2 ⟨hw_reg j, rfl⟩

end DVRGrassmannian

/-! ### Section 3: Theorem 4.1 — Substitution method for border rank -/

section SubstitutionTheorem

private lemma exists_finset_card_eq_finrank_span {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] {r : ℕ} (g : Fin r → M) :
    ∀ m ≤ Module.finrank K (Submodule.span K (Set.range g)),
      ∃ J : Finset (Fin r), J.card = m ∧
        Module.finrank K (Submodule.span K (g '' (J : Set (Fin r)))) = m
  | 0, _ => ⟨∅, by simp,
      by rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]⟩
  | m + 1, hm => by
    classical
    obtain ⟨J₀, hJ₀_card, hJ₀_dim⟩ := exists_finset_card_eq_finrank_span g m (Nat.le_of_succ_le hm)
    let S₀ : Submodule K M := Submodule.span K (g '' (J₀ : Set (Fin r)))
    let S : Submodule K M := Submodule.span K (Set.range g)
    have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range g)
    have : FiniteDimensional K S₀ :=
      FiniteDimensional.span_of_finite K ((J₀.finite_toSet).image g)
    have hS₀_dim : Module.finrank K S₀ = m := hJ₀_dim
    have hnot_le : ¬ S ≤ S₀ := fun hle ↦ by
      have hle_dim : Module.finrank K S ≤ Module.finrank K S₀ := Submodule.finrank_mono hle
      change m + 1 ≤ Module.finrank K S at hm
      omega
    have hex : ∃ s₀ : Fin r, g s₀ ∉ S₀ := by
      by_contra hall; push Not at hall
      exact hnot_le (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hall s))
    obtain ⟨s₀, hs₀⟩ := hex
    have hs₀_notMem : s₀ ∉ J₀ := fun hmem ↦
      hs₀ (Submodule.subset_span ⟨s₀, hmem, rfl⟩)
    have hgs₀_ne : g s₀ ≠ 0 := fun h0 ↦ hs₀ (h0 ▸ S₀.zero_mem)
    have hinf : (K ∙ g s₀) ⊓ S₀ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hx₁, hx₂⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · exact False.elim (hs₀ (by simpa [inv_smul_smul₀ hc] using S₀.smul_mem c⁻¹ hx₂))
    refine ⟨insert s₀ J₀, Finset.card_insert_of_notMem hs₀_notMem ▸ congrArg Nat.succ hJ₀_card, ?_⟩
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ g s₀) S₀
    rw [hinf, finrank_bot, finrank_span_singleton hgs₀_ne, hS₀_dim] at hsup
    dsimp only [S₀] at hsup
    omega

section AlgClosed

variable {k U V W : Type*} [Field k] [IsAlgClosed k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]

/-- **Substitution Method for Border Rank (Theorem 4.1, existence form)**: for any mode-1 concise
tensor `T ∈ U^* ⊗ V ⊗ W` over an algebraically closed field `k` and `d ≤ dim U`, there exists a
`d`-dimensional subspace `U' ≤ U` with `dim U - d + R̲(T|_{U'}) ≤ R̲(T)`. -/
theorem exists_submodule_finrank_eq_borderRank_restrictLeft
    {T : Tensor3 k (Module.Dual k U) V W} (hT : IsConciseLeft T) {d : ℕ}
    (hd : d ≤ Module.finrank k U) :
    ∃ U' : Submodule k U, Module.finrank k U' = d ∧
      Module.finrank k U - d + borderRank (restrictLeft T U') ≤ borderRank T := by
  classical
  set r := borderRank T
  set n := Module.finrank k U
  have hnr : n ≤ r := by
    dsimp only [n]
    rw [← isConciseLeft_iff_finrank_range_flatten₁.1 hT]
    exact finrank_range_flatten₁_le_borderRank T
  obtain ⟨f, v, w, h𝒯⟩ :=
    (borderRank_le_iff_exists_approxPolyadicDecomp (k := k) (T := T) (r := r)).1 le_rfl
  set 𝒯 := ∑ s : Fin r, pureTensor3 (k := RatFunc k) (f s) (v s) (w s)
  let bU := Module.finBasis k U
  let bU' := bU.baseChange (RatFunc k)
  have : FiniteDimensional (RatFunc k) (EpsSpace k U) := Module.Finite.of_basis bU'
  have hdimE : Module.finrank (RatFunc k) (EpsSpace k U) = n := by
    rw [Module.finrank_eq_card_basis bU', Fintype.card_fin]
  let g : Fin r → Module.Dual (RatFunc k) (EpsSpace k U) := fun s ↦ epsDualEquiv (f s)
  let S := Submodule.span (RatFunc k) (Set.range g)
  have hcoann_bot : S.dualCoannihilator = ⊥ := by
    by_contra hne
    obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let 𝒲₁ : Submodule (RatFunc k) (EpsSpace k U) := RatFunc k ∙ z
    obtain ⟨ℱ₁, F₁, _, hF₁_inj, hrng₁, hlim₁⟩ :=
      exists_isOpLimitAtZero_range_eq 𝒲₁ (finrank_span_singleton hz_ne)
    have hℱ₁_zero : ∀ s : Fin r, epsTranspose ℱ₁ (f s) = 0 := fun s ↦ by
      apply epsDualEquiv.injective
      rw [map_zero, epsDualEquiv_epsTranspose]
      apply LinearMap.ext
      intro x
      have hfx : ℱ₁ x ∈ 𝒲₁ := hrng₁ ▸ LinearMap.mem_range_self ℱ₁ x
      have hfxS : ℱ₁ x ∈ S.dualCoannihilator :=
        ((Submodule.span_singleton_le_iff_mem _ _).2 hz_mem) hfx
      exact (Submodule.mem_dualCoannihilator _).1 hfxS (g s)
        (Submodule.subset_span (Set.mem_range_self s))
    have hmap_zero : mapTensor3 (epsTranspose ℱ₁) LinearMap.id LinearMap.id 𝒯 = 0 := by
      simp [𝒯, map_sum, hℱ₁_zero]
    have hlim_T : HasTensorLimitAtZero
        (mapTensor3 (epsTranspose ℱ₁) LinearMap.id LinearMap.id 𝒯)
        (mapTensor3 (Module.Dual.transpose F₁) LinearMap.id LinearMap.id T) :=
      hlim₁.epsTranspose.mapTensor3_hasTensorLimitAtZero isOpLimitAtZero_id isOpLimitAtZero_id h𝒯
    rw [hmap_zero] at hlim_T
    have hT_zero : mapTensor3 (Module.Dual.transpose F₁) LinearMap.id LinearMap.id T = 0 :=
      (hasTensorLimitAtZero_zero.unique hlim_T).symm
    let e₀ : Fin 1 → k := Pi.single (0 : Fin 1) (1 : k)
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 (0 : Fin 1); simp [e₀] at h1
    have hker : F₁ e₀ ∈ LinearMap.ker (tensorToLin₁ T) := by
      rw [LinearMap.mem_ker]
      have h1 := congrArg (fun X ↦ tensorToLin₁ X e₀) hT_zero
      simpa [tensorToLin₁_mapTensor3_transpose] using h1
    rw [(isConciseLeft_def T).1 hT, Submodule.mem_bot] at hker
    exact he₀_ne (hF₁_inj (hker.trans (map_zero F₁).symm))
  have hS_dim : Module.finrank (RatFunc k) S = n := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    rw [hcoann_bot, finrank_bot, hdimE, add_zero] at h1
    exact h1
  obtain ⟨J, hJ_card, hJ_dim⟩ :=
    exists_finset_card_eq_finrank_span (K := RatFunc k) g (n - d) (by
      dsimp only [S] at hS_dim
      rw [hS_dim]
      exact Nat.sub_le n d)
  let Φ := Submodule.span (RatFunc k) (g '' (J : Set (Fin r)))
  let 𝒲 := Φ.dualCoannihilator
  have h𝒲_dim : Module.finrank (RatFunc k) 𝒲 = d := by
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
    change Module.finrank (RatFunc k) Φ + Module.finrank (RatFunc k) 𝒲 = _ at h1
    rw [hJ_dim, hdimE] at h1
    omega
  obtain ⟨ℱ, F₀, _, hF₀_inj, hrng, hlim⟩ := exists_isOpLimitAtZero_range_eq 𝒲 h𝒲_dim
  let U'₀ : Submodule k U := LinearMap.range F₀
  have hU'₀_dim : Module.finrank k U'₀ = d := by
    rw [LinearMap.finrank_range_of_inj hF₀_inj, Module.finrank_fin_fun]
  let e₀ : (Fin d → k) ≃ₗ[k] U'₀ := LinearEquiv.ofInjective F₀ hF₀_inj
  have hF₀_fac : U'₀.subtype ∘ₗ e₀.toLinearMap = F₀ := by ext p; rfl
  have hT_eq : mapTensor3 (Module.Dual.transpose F₀) LinearMap.id LinearMap.id T =
      equivTensor3 e₀.dualMap (LinearEquiv.refl k V) (LinearEquiv.refl k W)
        (restrictLeft T U'₀) := by
    rw [← hF₀_fac, Module.Dual.transpose_comp, equivTensor3_apply, restrictLeft_def,
      mapTensor3_mapTensor3]
    rfl
  have hℱ_zero : ∀ s ∈ J, epsTranspose ℱ (f s) = 0 := fun s hs ↦ by
    apply epsDualEquiv.injective
    rw [map_zero, epsDualEquiv_epsTranspose]
    apply LinearMap.ext
    intro x
    have hfx : ℱ x ∈ 𝒲 := hrng ▸ LinearMap.mem_range_self ℱ x
    exact (Submodule.mem_dualCoannihilator _).1 hfx (g s)
      (Submodule.subset_span ⟨s, hs, rfl⟩)
  let eJc : Fin (Jᶜ.card) ≃ {s : Fin r // s ∈ Jᶜ} := Jᶜ.equivFin.symm
  have hmap_sum : mapTensor3 (epsTranspose ℱ) LinearMap.id LinearMap.id 𝒯 =
      ∑ j : Fin (Jᶜ.card),
        pureTensor3 (epsTranspose ℱ (f (eJc j).1)) (v (eJc j).1) (w (eJc j).1) := by
    have hsum1 : mapTensor3 (epsTranspose ℱ) LinearMap.id LinearMap.id 𝒯 =
        ∑ s : Fin r, pureTensor3 (epsTranspose ℱ (f s)) (v s) (w s) := by
      simp [𝒯, map_sum]
    rw [hsum1, ← Finset.sum_add_sum_compl J]
    have hJ0 : ∑ s ∈ J, pureTensor3 (k := RatFunc k) (epsTranspose ℱ (f s)) (v s) (w s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [hℱ_zero s hs]
    rw [hJ0, zero_add, ← Finset.sum_coe_sort Jᶜ]
    exact (Equiv.sum_comp eJc _).symm
  have hlim_hat : HasTensorLimitAtZero
      (∑ j : Fin (Jᶜ.card),
        pureTensor3 (epsTranspose ℱ (f (eJc j).1)) (v (eJc j).1) (w (eJc j).1))
      (mapTensor3 (Module.Dual.transpose F₀) LinearMap.id LinearMap.id T) := by
    rw [← hmap_sum]
    exact hlim.epsTranspose.mapTensor3_hasTensorLimitAtZero
      isOpLimitAtZero_id isOpLimitAtZero_id h𝒯
  have hbr_le : borderRank (restrictLeft T U'₀) ≤ Jᶜ.card := by
    rw [← borderRank_equivTensor3 e₀.dualMap (LinearEquiv.refl k V) (LinearEquiv.refl k W)
      (restrictLeft T U'₀), ← hT_eq]
    exact borderRank_le_iff_exists_approxPolyadicDecomp.2 ⟨_, _, _, hlim_hat⟩
  have hcards : J.card + Jᶜ.card = r := by simp
  refine ⟨U'₀, hU'₀_dim, ?_⟩
  omega

/-- **Substitution Method for Border Rank (Theorem 4.1, `sInf` form)**: for any mode-1 concise
tensor `T ∈ U^* ⊗ V ⊗ W` over an algebraically closed field `k` and `d ≤ dim U`,
`dim U - d + min { R̲(T|_{U'}) | dim U' = d } ≤ R̲(T)`. -/
theorem borderRank_ge_sub_add_sInf_restrictLeft
    {T : Tensor3 k (Module.Dual k U) V W} (hT : IsConciseLeft T) {d : ℕ}
    (hd : d ≤ Module.finrank k U) :
    Module.finrank k U - d +
      sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank T := by
  obtain ⟨U', hU', hle⟩ := exists_submodule_finrank_eq_borderRank_restrictLeft hT hd
  have hsInf : sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
      {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank (restrictLeft T U') :=
    Nat.sInf_le ⟨U', hU', rfl⟩
  omega

/-- **Theorem 4.1 for concise tensors**: for any concise `T ∈ U^* ⊗ V ⊗ W` and `d ≤ dim U`,
`dim U - d + min { R̲(T|_{U'}) | dim U' = d } ≤ R̲(T)`. -/
theorem IsConcise.borderRank_ge_sub_add_sInf_restrictLeft
    {T : Tensor3 k (Module.Dual k U) V W} (hT : IsConcise T) {d : ℕ}
    (hd : d ≤ Module.finrank k U) :
    Module.finrank k U - d +
      sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank T :=
  Papers.arxiv_1606_04253.borderRank_ge_sub_add_sInf_restrictLeft hT.isConciseLeft hd

/-- **Unconditional Rank-Adjusted Theorem 4.1**: for any tensor `T ∈ U^* ⊗ V ⊗ W` (without
assuming `IsConciseLeft T`) and `d ≤ dim U`,
`rk(T : U → V ⊗ W) - d + min { R̲(T|_{U'}) | dim U' = d } ≤ R̲(T)`. -/
theorem borderRank_ge_finrank_range_sub_add_sInf_restrictLeft
    (T : Tensor3 k (Module.Dual k U) V W) {d : ℕ} (hd : d ≤ Module.finrank k U) :
    Module.finrank k (LinearMap.range (tensorToLin₁ T)) - d +
      sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank T := by
  set r₁ := Module.finrank k (LinearMap.range (tensorToLin₁ T))
  by_cases hdr : d ≤ r₁
  · set K₀ := LinearMap.ker (tensorToLin₁ T)
    obtain ⟨S, hS⟩ := K₀.exists_isCompl
    have hS_dim : Module.finrank k S = r₁ := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (tensorToLin₁ T)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq K₀ S
      rw [hS.sup_eq_top, hS.inf_eq_bot, finrank_top, finrank_bot] at h2
      dsimp only [K₀] at h2
      dsimp only [r₁]
      omega
    have hTS_concise : IsConciseLeft (restrictLeft T S) := by
      rw [isConciseLeft_def, Submodule.eq_bot_iff]
      intro s hs
      rw [LinearMap.mem_ker, tensorToLin₁_restrictLeft] at hs
      have hmem : s.1 ∈ K₀ ⊓ S := ⟨LinearMap.mem_ker.2 hs, s.2⟩
      exact Subtype.ext ((Submodule.mem_bot k).1 (hS.inf_eq_bot ▸ hmem))
    obtain ⟨S', hS'_dim, hS'_le⟩ :=
      exists_submodule_finrank_eq_borderRank_restrictLeft hTS_concise (hS_dim ▸ hdr)
    let U' : Submodule k U := S'.map S.subtype
    have hU'_dim : Module.finrank k U' = d := by
      rw [Submodule.finrank_map_subtype_eq, hS'_dim]
    have hinj : Function.Injective (S.subtype ∘ₗ S'.subtype) :=
      S.injective_subtype.comp S'.injective_subtype
    let e : S' ≃ₗ[k] U' :=
      (LinearEquiv.ofInjective (S.subtype ∘ₗ S'.subtype) hinj).trans
        (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
    have he_sub : U'.subtype ∘ₗ e.toLinearMap = S.subtype ∘ₗ S'.subtype := by ext x; rfl
    have hbr_eq : borderRank (restrictLeft T U') =
        borderRank (restrictLeft (restrictLeft T S) S') := by
      rw [← borderRank_equivTensor3 e.dualMap (LinearEquiv.refl k V) (LinearEquiv.refl k W)
        (restrictLeft T U')]
      congr 1
      rw [equivTensor3_apply, restrictLeft_def, restrictLeft_def, restrictLeft_def,
        mapTensor3_mapTensor3, mapTensor3_mapTensor3,
        show (e.dualMap : Module.Dual k U' →ₗ[k] Module.Dual k S') =
          Module.Dual.transpose e.toLinearMap from rfl,
        ← Module.Dual.transpose_comp, ← Module.Dual.transpose_comp, he_sub]
      rfl
    have hsInf : sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank (restrictLeft T U') :=
      Nat.sInf_le ⟨U', hU'_dim, rfl⟩
    have hbr_TS : borderRank (restrictLeft T S) ≤ borderRank T := borderRank_restrictLeft_le T S
    rw [hS_dim, ← hbr_eq] at hS'_le
    omega
  · obtain ⟨U', hU'⟩ := exists_submodule_finrank_eq (k := k) hd
    have hsInf : sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k U | Module.finrank k U' = d}) ≤ borderRank (restrictLeft T U') :=
      Nat.sInf_le ⟨U', hU', rfl⟩
    have hbr : borderRank (restrictLeft T U') ≤ borderRank T := borderRank_restrictLeft_le T U'
    omega

end AlgClosed

end SubstitutionTheorem

/-! ### Section 4: Corollary 4.2 — Slice rank lower bound and formalization-note counterexamples -/

section SliceRankAndCounterexamples

section CommRing

variable {k U V W U' V' W' : Type*} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- Mode-1 slice `Tu ∈ V ⊗[k] W` of `T ∈ U^* ⊗ V ⊗ W` at `u ∈ U`. -/
def sliceTensor (T : Tensor3 k (Module.Dual k U) V W) (u : U) : V ⊗[k] W :=
  tensorToLin₁ T u

theorem sliceTensor_def (T : Tensor3 k (Module.Dual k U) V W) (u : U) :
    sliceTensor T u = tensorToLin₁ T u := by rfl

@[simp] theorem sliceTensor_zero_left (u : U) :
    sliceTensor (0 : Tensor3 k (Module.Dual k U) V W) u = 0 := by simp [sliceTensor_def]

@[simp] theorem sliceTensor_zero_right (T : Tensor3 k (Module.Dual k U) V W) :
    sliceTensor T 0 = 0 := by simp [sliceTensor_def]

@[simp] theorem sliceTensor_pureTensor3 (α : Module.Dual k U) (v : V) (w : W) (u : U) :
    sliceTensor (pureTensor3 α v w) u = α u • (v ⊗ₜ[k] w) :=
  tensorToLin₁_pureTensor3 α v w u

@[simp] theorem sliceTensor_restrictLeft (T : Tensor3 k (Module.Dual k U) V W)
    (S : Submodule k U) (s : S) :
    sliceTensor (restrictLeft T S) s = sliceTensor T s.1 :=
  tensorToLin₁_restrictLeft T S s

/-- Minimum nonzero mode-1 slice rank `m(T) = min_{u ∈ U \ {0}} rk(Tu)` of `T ∈ U^* ⊗ V ⊗ W`. -/
noncomputable def minSliceRank (T : Tensor3 k (Module.Dual k U) V W) : ℕ :=
  sInf ((fun u : U ↦ tensor2Rank (sliceTensor T u)) '' {u : U | u ≠ 0})

theorem minSliceRank_def (T : Tensor3 k (Module.Dual k U) V W) :
    minSliceRank T =
      sInf ((fun u : U ↦ tensor2Rank (sliceTensor T u)) '' {u : U | u ≠ 0}) := by rfl

theorem minSliceRank_le_of_ne_zero (T : Tensor3 k (Module.Dual k U) V W) {u : U} (hu : u ≠ 0) :
    minSliceRank T ≤ tensor2Rank (sliceTensor T u) :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem le_minSliceRank_iff [Nontrivial U] {T : Tensor3 k (Module.Dual k U) V W} {m : ℕ} :
    m ≤ minSliceRank T ↔ ∀ u : U, u ≠ 0 → m ≤ tensor2Rank (sliceTensor T u) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hne : ((fun u : U ↦ tensor2Rank (sliceTensor T u)) '' {u : U | u ≠ 0}).Nonempty :=
    ⟨tensor2Rank (sliceTensor T u₀), u₀, hu₀, rfl⟩
  rw [minSliceRank_def]
  exact ⟨fun h u hu ↦ le_trans h (Nat.sInf_le ⟨u, hu, rfl⟩),
    fun h ↦ le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)⟩

/-- If `1 ≤ minSliceRank T`, then `T` is automatically mode-1 concise (`IsConciseLeft T`). -/
theorem isConciseLeft_of_minSliceRank_pos {T : Tensor3 k (Module.Dual k U) V W}
    (h : 1 ≤ minSliceRank T) : IsConciseLeft T := by
  rw [isConciseLeft_def, Submodule.eq_bot_iff]
  intro u hu
  by_contra hu0
  have hle := minSliceRank_le_of_ne_zero T hu0
  rw [sliceTensor_def, LinearMap.mem_ker.1 hu, tensor2Rank_zero] at hle
  omega

@[simp] theorem minSliceRank_equivTensor3_dualMap (E : U' ≃ₗ[k] U) (F₂ : V ≃ₗ[k] V')
    (F₃ : W ≃ₗ[k] W') (T : Tensor3 k (Module.Dual k U) V W) :
    minSliceRank (equivTensor3 E.dualMap F₂ F₃ T) = minSliceRank T := by
  rw [minSliceRank_def, minSliceRank_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨u', hu', hr⟩ ↦ ⟨E u', fun h0 ↦ hu' (E.injective (h0.trans (map_zero E).symm)), ?_⟩,
    fun ⟨u, hu, hr⟩ ↦
      ⟨E.symm u, fun h0 ↦ hu (E.symm.injective (h0.trans (map_zero E.symm).symm)), ?_⟩⟩
  · have hcongr : TensorProduct.map F₂.toLinearMap F₃.toLinearMap =
        (TensorProduct.congr F₂ F₃).toLinearMap := by ext v w; rfl
    rw [← hr]
    simp only [sliceTensor_def, equivTensor3_apply,
      show E.dualMap.toLinearMap = Module.Dual.transpose E.toLinearMap from rfl,
      tensorToLin₁_mapTensor3_transpose, hcongr, LinearEquiv.coe_coe, tensor2Rank_congr]
  · have hcongr : TensorProduct.map F₂.toLinearMap F₃.toLinearMap =
        (TensorProduct.congr F₂ F₃).toLinearMap := by ext v w; rfl
    rw [← hr]
    simp only [sliceTensor_def, equivTensor3_apply,
      show E.dualMap.toLinearMap = Module.Dual.transpose E.toLinearMap from rfl,
      tensorToLin₁_mapTensor3_transpose, hcongr, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, tensor2Rank_congr]

end CommRing

section Field

variable {k U V W U' V' W' : Type*} [Field k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- Minimum nonzero bilinear slice rank `min_{u ∈ U \ {0}} dim φ(u, V)` of a bilinear map `φ`. -/
noncomputable def minBilinSliceRank (φ : U →ₗ[k] V →ₗ[k] W) : ℕ :=
  sInf ((fun u : U ↦ Module.finrank k (LinearMap.range (φ u))) '' {u : U | u ≠ 0})

theorem minBilinSliceRank_def (φ : U →ₗ[k] V →ₗ[k] W) :
    minBilinSliceRank φ =
      sInf ((fun u : U ↦ Module.finrank k (LinearMap.range (φ u))) '' {u : U | u ≠ 0}) := by rfl

theorem minBilinSliceRank_le_of_ne_zero (φ : U →ₗ[k] V →ₗ[k] W) {u : U} (hu : u ≠ 0) :
    minBilinSliceRank φ ≤ Module.finrank k (LinearMap.range (φ u)) :=
  Nat.sInf_le ⟨u, hu, rfl⟩

theorem le_minBilinSliceRank_iff [Nontrivial U] {φ : U →ₗ[k] V →ₗ[k] W} {m : ℕ} :
    m ≤ minBilinSliceRank φ ↔
      ∀ u : U, u ≠ 0 → m ≤ Module.finrank k (LinearMap.range (φ u)) := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hne : ((fun u : U ↦ Module.finrank k (LinearMap.range (φ u))) '' {u : U | u ≠ 0}).Nonempty :=
    ⟨Module.finrank k (LinearMap.range (φ u₀)), u₀, hu₀, rfl⟩
  rw [minBilinSliceRank_def]
  exact ⟨fun h u hu ↦ le_trans h (Nat.sInf_le ⟨u, hu, rfl⟩),
    fun h ↦ le_csInf hne (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)⟩

/-- Over finite-dimensional spaces, `minSliceRank (bilinEquivTensor φ) = minBilinSliceRank φ`. -/
@[simp] theorem minSliceRank_bilinEquivTensor
    [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    (φ : U →ₗ[k] V →ₗ[k] W) :
    minSliceRank (bilinEquivTensor φ) = minBilinSliceRank φ := by
  rw [minSliceRank_def, minBilinSliceRank_def]
  have hfun : (fun u : U ↦ tensor2Rank (sliceTensor (bilinEquivTensor φ) u)) =
      fun u : U ↦ Module.finrank k (LinearMap.range (φ u)) := by
    ext u
    rw [sliceTensor_def, tensor2Rank_eq_finrank_range_matToLin, tensorToLin₁_bilinEquivTensor,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [hfun]

/-- Invariance of `minSliceRank` under arbitrary `equivTensor3` equivalences on finite-dimensional
mode-1 spaces. -/
@[simp] theorem minSliceRank_equivTensor3 [FiniteDimensional k U] [FiniteDimensional k U']
    (F₁ : Module.Dual k U ≃ₗ[k] Module.Dual k U') (F₂ : V ≃ₗ[k] V') (F₃ : W ≃ₗ[k] W')
    (T : Tensor3 k (Module.Dual k U) V W) :
    minSliceRank (equivTensor3 F₁ F₂ F₃ T) = minSliceRank T := by
  let E : U' ≃ₗ[k] U :=
    (Module.evalEquiv k U').trans (F₁.dualMap.trans (Module.evalEquiv k U).symm)
  have hE : E.dualMap = F₁ := by ext α u'; simp [E]
  rw [← hE, minSliceRank_equivTensor3_dualMap]

/-- Equivalent tensors of equal finite-dimensional format have equal `minSliceRank`. -/
theorem IsEquivalent.minSliceRank_eq
    [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k U'] [FiniteDimensional k V'] [FiniteDimensional k W']
    (hU : Module.finrank k U = Module.finrank k U')
    (hV : Module.finrank k V = Module.finrank k V')
    (hW : Module.finrank k W = Module.finrank k W')
    {T₁ : Tensor3 k (Module.Dual k U) V W} {T₂ : Tensor3 k (Module.Dual k U') V' W'}
    (hEq : IsEquivalent T₁ T₂) :
    minSliceRank T₁ = minSliceRank T₂ := by
  have hU_dual : Module.finrank k (Module.Dual k U) = Module.finrank k (Module.Dual k U') := by
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, hU]
  obtain ⟨F₁, F₂, F₃, rfl⟩ := (isEquivalent_iff_exists_equivTensor3 hU_dual hV hW).1 hEq
  exact minSliceRank_equivTensor3 F₁ F₂ F₃ T₂

/-- Restricting `T ∈ U^* ⊗ V ⊗ W` to `k ∙ u` yields a tensor of rank
`tensor2Rank (sliceTensor T u)`. -/
@[simp] theorem tensorRank_restrictLeft_span_singleton
    (T : Tensor3 k (Module.Dual k U) V W) (u : U) :
    tensorRank (restrictLeft T (k ∙ u)) = tensor2Rank (sliceTensor T u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [Submodule.span_zero_singleton]
    have : Subsingleton (Module.Dual k (⊥ : Submodule k U)) := inferInstance
    rw [Subsingleton.elim (restrictLeft T ⊥) 0, tensorRank_zero, sliceTensor_zero_right,
      tensor2Rank_zero]
  · set U' : Submodule k U := k ∙ u
    have : FiniteDimensional k U' := FiniteDimensional.span_singleton k u
    let e : k ≃ₗ[k] U' := LinearEquiv.toSpanNonzeroSingleton k U u hu
    let α₀ : Module.Dual k U' := e.symm.toLinearMap
    let u₀ : U' := ⟨u, Submodule.subset_span rfl⟩
    have hx_eq : ∀ x : U', x = α₀ x • u₀ := fun x ↦ by
      have hx := e.apply_symm_apply x
      exact hx.symm
    obtain ⟨v, w, hM⟩ := exists_sum_tmul_tensor2Rank (sliceTensor T u)
    have hT_eq : restrictLeft T U' =
        ∑ s : Fin (tensor2Rank (sliceTensor T u)), pureTensor3 α₀ (v s) (w s) := by
      apply flatten₁_bijective.injective
      ext Ψ
      obtain ⟨x, rfl⟩ := (Module.evalEquiv k U').surjective Ψ
      change tensorToLin₁ (restrictLeft T U') x =
        tensorToLin₁ (∑ s, pureTensor3 α₀ (v s) (w s)) x
      have hM' : tensorToLin₁ T u = ∑ s, v s ⊗ₜ[k] w s := by
        rw [← sliceTensor_def]
        exact hM
      rw [tensorToLin₁_restrictLeft]
      conv_lhs => rw [hx_eq x, Submodule.coe_smul_of_tower, LinearMap.map_smul]
      change α₀ x • tensorToLin₁ T u = _
      rw [hM', Finset.smul_sum, tensorToLin₁_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [tensorToLin₁_pureTensor3]
    refine le_antisymm
      (tensorRank_le_iff.2 ((hasPolyadicDecomp_def _ _).2 ⟨fun _ ↦ α₀, v, w, hT_eq⟩)) ?_
    obtain ⟨β, v', w', hdecomp⟩ :=
      (hasPolyadicDecomp_def _ _).1 (hasPolyadicDecomp_tensorRank (restrictLeft T U'))
    refine tensor2Rank_le_iff.2 ⟨fun s ↦ β s u₀ • v' s, w', ?_⟩
    calc sliceTensor T u
        = tensorToLin₁ (restrictLeft T U') u₀ := (tensorToLin₁_restrictLeft T U' u₀).symm
      _ = ∑ s, β s u₀ • (v' s ⊗ₜ[k] w' s) := by
          conv_lhs => rw [hdecomp]
          rw [tensorToLin₁_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun s _ ↦ tensorToLin₁_pureTensor3 (β s) (v' s) (w' s) u₀
      _ = ∑ s, (β s u₀ • v' s) ⊗ₜ[k] w' s :=
          Finset.sum_congr rfl fun s _ ↦ (TensorProduct.smul_tmul' _ _ _).symm

/-- Over finite-dimensional `V` and `W`, the border rank of `T|_{k ∙ u}` equals the binary rank of
the slice `Tu ∈ V ⊗ W` (formalizing line 480 of `20-blaeser-lysikov.tex`). -/
@[simp] theorem borderRank_restrictLeft_span_singleton [FiniteDimensional k V]
    [FiniteDimensional k W] (T : Tensor3 k (Module.Dual k U) V W) (u : U) :
    borderRank (restrictLeft T (k ∙ u)) = tensor2Rank (sliceTensor T u) := by
  have : FiniteDimensional k (k ∙ u : Submodule k U) := FiniteDimensional.span_singleton k u
  have hle : Module.finrank k (Module.Dual k (k ∙ u : Submodule k U)) ≤ 1 := by
    rw [Subspace.dual_finrank_eq]
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · exact (finrank_span_singleton hu).le
  rw [borderRank_eq_tensorRank_of_finrank_left_le_one hle, tensorRank_restrictLeft_span_singleton]

private lemma sInf_borderRank_restrictLeft_one_eq_minSliceRank [FiniteDimensional k U]
    [FiniteDimensional k V] [FiniteDimensional k W] (T : Tensor3 k (Module.Dual k U) V W) :
    sInf ((fun U' : Submodule k U ↦ borderRank (restrictLeft T U')) ''
      {U' : Submodule k U | Module.finrank k U' = 1}) = minSliceRank T := by
  rw [minSliceRank_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨U', hU', hr⟩ ↦ ?_, fun ⟨u, hu, hr⟩ ↦ ?_⟩
  · let b := Module.finBasisOfFinrankEq k U' hU'
    let u : U := (b 0).1
    have hu : u ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
    have hspan_le : (k ∙ u) ≤ U' := (Submodule.span_singleton_le_iff_mem _ _).2 (b 0).2
    have hspan_eq : (k ∙ u) = U' := Submodule.eq_of_le_of_finrank_eq hspan_le
      ((finrank_span_singleton hu).trans hU'.symm)
    refine ⟨u, hu, ?_⟩
    rw [← hr, ← hspan_eq, borderRank_restrictLeft_span_singleton]
  · refine ⟨k ∙ u, finrank_span_singleton hu, ?_⟩
    rw [borderRank_restrictLeft_span_singleton, hr]

section AlgClosed

variable [IsAlgClosed k] [FiniteDimensional k U] [FiniteDimensional k V] [FiniteDimensional k W]

/-- **Corollary 4.2 (mode-1 concise form)**: for any mode-1 concise
tensor `T ∈ U^* ⊗ V ⊗ W` with `1 ≤ dim U` over an algebraically closed field `k`,
`dim U - 1 + m(T) ≤ R̲(T)`. -/
theorem borderRank_ge_sub_one_add_minSliceRank {T : Tensor3 k (Module.Dual k U) V W}
    (hT : IsConciseLeft T) (hU : 1 ≤ Module.finrank k U) :
    Module.finrank k U - 1 + minSliceRank T ≤ borderRank T := by
  simpa [sInf_borderRank_restrictLeft_one_eq_minSliceRank] using
    borderRank_ge_sub_add_sInf_restrictLeft hT hU

/-- **Corollary 4.2 (positive minimum slice rank form)**: if `U` is nontrivial and
`1 ≤ minSliceRank T`, then `IsConciseLeft T` holds automatically and `dim U - 1 + m(T) ≤ R̲(T)`. -/
theorem borderRank_ge_sub_one_add_minSliceRank_of_pos [Nontrivial U]
    {T : Tensor3 k (Module.Dual k U) V W} (hpos : 1 ≤ minSliceRank T) :
    Module.finrank k U - 1 + minSliceRank T ≤ borderRank T :=
  borderRank_ge_sub_one_add_minSliceRank (isConciseLeft_of_minSliceRank_pos hpos) Module.finrank_pos

/-- **Unconditional Rank-Adjusted Corollary 4.2**: for every tensor `T ∈ U^* ⊗ V ⊗ W` over an
algebraically closed field `k`, `rk(T : U → V ⊗ W) - 1 + m(T) ≤ R̲(T)`. -/
theorem borderRank_ge_finrank_range_sub_one_add_minSliceRank
    (T : Tensor3 k (Module.Dual k U) V W) :
    Module.finrank k (LinearMap.range (tensorToLin₁ T)) - 1 + minSliceRank T ≤ borderRank T := by
  rcases Nat.eq_zero_or_pos (Module.finrank k U) with h0 | h1
  · have : Subsingleton U := Module.finrank_zero_iff.1 h0
    have hset : {u : U | u ≠ 0} = ∅ := by ext u; simp [Subsingleton.elim u 0]
    have hm : minSliceRank T = 0 := by simp [minSliceRank_def, hset]
    have hrng : Module.finrank k (LinearMap.range (tensorToLin₁ T)) = 0 := by
      have hle := LinearMap.finrank_range_le (tensorToLin₁ T)
      omega
    simp [hm, hrng]
  · simpa [sInf_borderRank_restrictLeft_one_eq_minSliceRank] using
      borderRank_ge_finrank_range_sub_add_sInf_restrictLeft T h1

end AlgClosed

end Field

/-- **Counterexample to Theorem 4.1 without mode-1 conciseness**: over any field `k`
(hence in particular any algebraically closed field), the nonzero rank-1 tensor
`T = e₀^* ⊗ e₀ ⊗ e₀ ∈ (k^3)^* ⊗ k^2 ⊗ k^2` (`dim U = 3`, `d = 1`) satisfies `R̲(T) = 1` while
`dim U - 1 + min_{dim U' = 1} R̲(T|_{U'}) = 2`. -/
theorem counterexample_thm4_1_not_conciseLeft (k : Type*) [Field k] :
    let T : Tensor3 k (Module.Dual k (Fin 3 → k)) (Fin 2 → k) (Fin 2 → k) :=
      pureTensor3 (LinearMap.proj (0 : Fin 3))
        (Pi.single (0 : Fin 2) (1 : k)) (Pi.single (0 : Fin 2) (1 : k))
    T ≠ 0 ∧ borderRank T < Module.finrank k (Fin 3 → k) - 1 +
      sInf ((fun U' : Submodule k (Fin 3 → k) ↦ borderRank (restrictLeft T U')) ''
        {U' : Submodule k (Fin 3 → k) | Module.finrank k U' = 1}) := by
  intro T
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h1 := congrArg
      (fun X : Tensor3 k (Module.Dual k (Fin 3 → k)) (Fin 2 → k) (Fin 2 → k) ↦
        matToLin (tensorToLin₁ X (Pi.single (0 : Fin 3) (1 : k)))
          (LinearMap.proj (0 : Fin 2)) (0 : Fin 2)) h0
    dsimp only [T] at h1
    rw [tensorToLin₁_pureTensor3, map_smul, LinearMap.smul_apply, matToLin_tmul] at h1
    simp at h1
  have hbr_le : borderRank T ≤ 1 :=
    (borderRank_le_tensorRank T).trans (tensorRank_pureTensor3_le_one _ _ _)
  have hdim : Module.finrank k (Fin 3 → k) = 3 := Module.finrank_fin_fun k
  refine ⟨hT_ne, ?_⟩
  rw [hdim]
  omega

/-- **Counterexample to Corollary 4.2 without mode-1 conciseness**: over any field `k`
(hence in particular any algebraically closed field), the nonzero rank-1 tensor
`T = e₀^* ⊗ e₀ ⊗ e₀ ∈ (k^3)^* ⊗ k^2 ⊗ k^2` satisfies `R̲(T) = 1 < 2 = dim U - 1 + m(T)`. -/
theorem counterexample_cor4_2_not_conciseLeft (k : Type*) [Field k] :
    let T : Tensor3 k (Module.Dual k (Fin 3 → k)) (Fin 2 → k) (Fin 2 → k) :=
      pureTensor3 (LinearMap.proj (0 : Fin 3))
        (Pi.single (0 : Fin 2) (1 : k)) (Pi.single (0 : Fin 2) (1 : k))
    T ≠ 0 ∧ borderRank T < Module.finrank k (Fin 3 → k) - 1 + minSliceRank T := by
  intro T
  obtain ⟨hT_ne, hlt⟩ := counterexample_thm4_1_not_conciseLeft k
  rw [sInf_borderRank_restrictLeft_one_eq_minSliceRank] at hlt
  exact ⟨hT_ne, hlt⟩

end SliceRankAndCounterexamples

end Papers.arxiv_1606_04253
