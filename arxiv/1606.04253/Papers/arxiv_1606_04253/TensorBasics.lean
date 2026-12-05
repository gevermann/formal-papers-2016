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

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import TauCeti.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Three-Way Tensors, Bilinear Maps, Rank, Conciseness, and Border Rank

This module develops the foundational linear-algebraic and Zariski-topological theory of
three-way tensors, structural tensors of bilinear maps and algebras, restriction and equivalence,
mode flattenings, conciseness, polyadic rank, and border rank used in the study of tensor and
algebra degenerations by Bläser and Lysikov (`arXiv:1606.04253v1`).

## Main declarations

* `Papers.arxiv_1606_04253.vecZariskiClosure`: basis-free Zariski closure operator on subsets of
  an arbitrary `k`-vector space `V`, bridged on finite-dimensional spaces to
  `MvPolynomial.zariskiClosure` under any linear coordinate equivalence
  (`mem_vecZariskiClosure_iff_linearEquiv`, `vecZariskiClosure_eq_preimage_zariskiClosure`), with
  Zariski closedness of kernels and bounded-rank loci (`vecZariskiClosure_isClosed_ker`,
  `vecZariskiClosure_isClosed_rank_le`, `vecZariskiClosure_isClosed_finrank_range_le`).
* `Papers.arxiv_1606_04253.Tensor3`, `Papers.arxiv_1606_04253.pureTensor3`,
  `Papers.arxiv_1606_04253.IsDecomposable`, `Papers.arxiv_1606_04253.mapTensor3`,
  `Papers.arxiv_1606_04253.equivTensor3`: three-way tensor products `(V₁ ⊗[k] V₂) ⊗[k] V₃`, pure
  tensors, decomposability, and functoriality.
* `Papers.arxiv_1606_04253.tensorToBilin`, `Papers.arxiv_1606_04253.bilinEquivTensor`,
  `Papers.arxiv_1606_04253.IsUnitalBilinWith`, `Papers.arxiv_1606_04253.IsUnitalBilin`,
  `Papers.arxiv_1606_04253.algMulBilin`, `Papers.arxiv_1606_04253.algTensor`,
  `Papers.arxiv_1606_04253.piMulBilin`, `Papers.arxiv_1606_04253.piAlgTensor`,
  `Papers.arxiv_1606_04253.diagTensor`, `Papers.arxiv_1606_04253.HasFormat`: structural tensors
  of bilinear maps and algebras, unital bilinear maps, diagonal unit tensors, and formats.
* `Papers.arxiv_1606_04253.IsRestrictionOp`, `Papers.arxiv_1606_04253.IsRestriction`,
  `Papers.arxiv_1606_04253.IsEquivalent`, `isEquivalent_iff_exists_equivTensor3`,
  `Papers.arxiv_1606_04253.matToLin`, `Papers.arxiv_1606_04253.tensor2Rank`,
  `Papers.arxiv_1606_04253.flatten₁`, `Papers.arxiv_1606_04253.flatten₂`,
  `Papers.arxiv_1606_04253.flatten₃`, `Papers.arxiv_1606_04253.IsConcise`,
  `isConcise_iff_rank_flatten`, `IsUnitalBilin.isConcise_bilinEquivTensor`: restriction,
  equivalence, mode flattenings, binary rank, and conciseness.
* `Papers.arxiv_1606_04253.HasPolyadicDecomp`, `Papers.arxiv_1606_04253.tensorRank`,
  `Papers.arxiv_1606_04253.rankAtMostSet`, `Papers.arxiv_1606_04253.borderRank`,
  `Papers.arxiv_1606_04253.HasMinimalBorderRank`,
  `borderRank_eq_tensorRank_of_finrank_left_le_one`: polyadic rank, border rank, minimal border
  rank, and equality of rank and border rank when one factor has dimension `≤ 1`.

## Source correspondence

* Section 1 (Eq. (1), lines 53–77) and Section 2.1 (lines 98–124) of `20-blaeser-lysikov.tex`
  (`arXiv:1606.04253v1`), plus matrix border rank (lines 63 and 480).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_1606_04253

/-! ### Basis-free Zariski closure on vector spaces -/

section VecZariskiClosure

variable (k : Type*) [Field k]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Basis-free Zariski closure on a `k`-vector space `V`: `x` lies in the closure of `S ⊆ V` when
`f x ∈ MvPolynomial.zariskiClosure k (f '' S)` for every `f : V →ₗ[k] (Fin n → k)`. -/
def vecZariskiClosure : ClosureOperator (Set V) :=
  ClosureOperator.mk'
    (fun S ↦ {x : V | ∀ (n : ℕ) (f : V →ₗ[k] (Fin n → k)),
      f x ∈ MvPolynomial.zariskiClosure k (f '' S)})
    (fun _ _ hST _ hx n f ↦
      (MvPolynomial.zariskiClosure k).monotone (Set.image_mono hST) (hx n f))
    (fun S x hx _ f ↦ (MvPolynomial.zariskiClosure k).le_closure (f '' S) ⟨x, hx, rfl⟩)
    (fun S _ hx n f ↦ by
      have hsub : f '' {y : V | ∀ (m : ℕ) (g : V →ₗ[k] (Fin m → k)),
          g y ∈ MvPolynomial.zariskiClosure k (g '' S)} ⊆
          MvPolynomial.zariskiClosure k (f '' S) := by rintro _ ⟨y, hy, rfl⟩; exact hy n f
      exact (MvPolynomial.zariskiClosure k).idempotent (f '' S) ▸
        (MvPolynomial.zariskiClosure k).monotone hsub (hx n f))

variable {k}

theorem mem_vecZariskiClosure_iff {S : Set V} {x : V} :
    x ∈ vecZariskiClosure k S ↔
      ∀ (n : ℕ) (f : V →ₗ[k] (Fin n → k)), f x ∈ MvPolynomial.zariskiClosure k (f '' S) := Iff.rfl

@[simp] theorem vecZariskiClosure_empty : vecZariskiClosure k (∅ : Set V) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hx ↦ by simpa using hx 0 (0 : V →ₗ[k] (Fin 0 → k))

@[simp] theorem vecZariskiClosure_univ : vecZariskiClosure k (Set.univ : Set V) = Set.univ :=
  (vecZariskiClosure k).closure_top

theorem subset_vecZariskiClosure (S : Set V) : S ⊆ vecZariskiClosure k S :=
  (vecZariskiClosure k).le_closure S

theorem vecZariskiClosure_mono {S T : Set V} (h : S ⊆ T) :
    vecZariskiClosure k S ⊆ vecZariskiClosure k T := (vecZariskiClosure k).monotone h

theorem vecZariskiClosure_idem (S : Set V) :
    vecZariskiClosure k (vecZariskiClosure k S) = vecZariskiClosure k S :=
  (vecZariskiClosure k).idempotent S

/-- Any `k`-linear map sends the Zariski closure of a set into the Zariski closure of its image. -/
theorem image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap
    (L : V →ₗ[k] W) (S : Set V) :
    L '' vecZariskiClosure k S ⊆ vecZariskiClosure k (L '' S) := by
  rintro _ ⟨x, hx, rfl⟩ n f
  simpa only [Set.image_image, LinearMap.comp_apply] using hx n (f ∘ₗ L)

/-- Linear equivalences commute with `vecZariskiClosure`. -/
theorem vecZariskiClosure_image_linearEquiv (e : V ≃ₗ[k] W) (S : Set V) :
    vecZariskiClosure k (e '' S) = e '' vecZariskiClosure k S := by
  refine Set.Subset.antisymm (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
    (image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap e.toLinearMap S)
  have h := image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap
    e.symm.toLinearMap (e '' S) ⟨y, hy, rfl⟩
  have hid : ⇑e.symm.toLinearMap '' (e '' S) = S := by ext x; simp
  rwa [hid] at h

theorem vecZariskiClosure_isClosed_image_linearEquiv_iff (e : V ≃ₗ[k] W) {S : Set V} :
    (vecZariskiClosure k).IsClosed (e '' S) ↔ (vecZariskiClosure k).IsClosed S := by
  rw [ClosureOperator.isClosed_iff_closure_le, ClosureOperator.isClosed_iff_closure_le,
    vecZariskiClosure_image_linearEquiv, Set.image_subset_image_iff e.injective]

/-- The preimage of a `vecZariskiClosure`-closed set under a linear map is closed. -/
theorem vecZariskiClosure_isClosed_preimage_linearMap (L : V →ₗ[k] W) {T : Set W}
    (hT : (vecZariskiClosure k).IsClosed T) : (vecZariskiClosure k).IsClosed (L ⁻¹' T) := by
  refine ClosureOperator.isClosed_iff_closure_le.2 fun x hx ↦ ?_
  have hLx := image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap L (L ⁻¹' T)
    ⟨x, hx, rfl⟩
  exact hT.closure_eq ▸ vecZariskiClosure_mono (Set.image_preimage_subset L T) hLx

theorem vecZariskiClosure_isClosed_singleton_zero :
    (vecZariskiClosure k).IsClosed ({0} : Set V) := by
  refine ClosureOperator.isClosed_iff_closure_le.2 fun x hx ↦ Set.mem_singleton_iff.2 ?_
  refine (Module.forall_dual_apply_eq_zero_iff k x).mp fun α ↦ ?_
  let f : V →ₗ[k] (Fin 1 → k) := LinearMap.pi fun _ ↦ α
  have hfx := hx 1 f
  have himg : f '' ({0} : Set V) = {(0 : Fin 1 → k)} := by simp
  have hker : ({(0 : Fin 1 → k)} : Set (Fin 1 → k)) =
      (LinearMap.ker (LinearMap.id : (Fin 1 → k) →ₗ[k] (Fin 1 → k)) : Set (Fin 1 → k)) := by
    ext y; simp
  rw [himg, hker, (MvPolynomial.zariskiClosure_isClosed_ker _).closure_eq] at hfx
  exact congr_fun (LinearMap.mem_ker.mp hfx) 0

/-- The kernel of any `k`-linear map is closed under `vecZariskiClosure`. -/
theorem vecZariskiClosure_isClosed_ker (L : V →ₗ[k] W) :
    (vecZariskiClosure k).IsClosed (LinearMap.ker L : Set V) := by
  have hker : (LinearMap.ker L : Set V) = L ⁻¹' ({0} : Set W) := by ext x; simp
  exact hker ▸ vecZariskiClosure_isClosed_preimage_linearMap L
    vecZariskiClosure_isClosed_singleton_zero

section CoordinateBridge

variable [FiniteDimensional k V] {ι : Type*}

/-- On a finite-dimensional `V`, `vecZariskiClosure k S` agrees with `MvPolynomial.zariskiClosure`
under every linear coordinate equivalence `e : V ≃ₗ[k] (ι → k)`. -/
theorem mem_vecZariskiClosure_iff_linearEquiv (e : V ≃ₗ[k] (ι → k)) {S : Set V} {x : V} :
    x ∈ vecZariskiClosure k S ↔ e x ∈ MvPolynomial.zariskiClosure k (e '' S) := by
  have : Module.Finite k (ι → k) := .equiv e
  have : Module.Finite k (ι →₀ k) := .of_injective Finsupp.lcoeFun DFunLike.coe_injective
  have : Finite ι := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ι))
  refine ⟨fun hx ↦ ?_, fun hex n f ↦ ?_⟩
  · cases nonempty_fintype ι
    let g : (ι → k) ≃ₗ[k] (Fin (Fintype.card ι) → k) :=
      LinearEquiv.piCongrLeft k (fun _ ↦ k) (Fintype.equivFin ι)
    have hgx := hx (Fintype.card ι) (g.toLinearMap ∘ₗ e.toLinearMap)
    have himg : (g.toLinearMap ∘ₗ e.toLinearMap) '' S = g '' (e '' S) := by
      ext y; simp [Set.mem_image]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, himg,
      MvPolynomial.zariskiClosure_image_linearEquiv g (e '' S)] at hgx
    exact (Set.mem_image _ _ _).1 hgx |>.elim fun z ⟨hz, hgz⟩ ↦ g.injective hgz ▸ hz
  · have h := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image_linearMap
      (f ∘ₗ e.symm.toLinearMap) (e '' S) ⟨e x, hex, rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply, Set.image_image] at h
    have himg : (fun z ↦ (f ∘ₗ e.symm.toLinearMap) (e z)) '' S = f '' S := by ext y; simp
    rwa [himg] at h

/-- On finite-dimensional `V`, `vecZariskiClosure k S` is `e ⁻¹' zariskiClosure k (e '' S)`. -/
theorem vecZariskiClosure_eq_preimage_zariskiClosure (e : V ≃ₗ[k] (ι → k)) (S : Set V) :
    vecZariskiClosure k S = e ⁻¹' MvPolynomial.zariskiClosure k (e '' S) :=
  Set.ext fun _ ↦ mem_vecZariskiClosure_iff_linearEquiv e

theorem vecZariskiClosure_isClosed_iff_linearEquiv (e : V ≃ₗ[k] (ι → k)) {S : Set V} :
    (vecZariskiClosure k).IsClosed S ↔ (MvPolynomial.zariskiClosure k).IsClosed (e '' S) := by
  rw [ClosureOperator.isClosed_iff_closure_le, ClosureOperator.isClosed_iff_closure_le,
    vecZariskiClosure_eq_preimage_zariskiClosure e]
  exact ⟨fun h y hy ↦ ⟨e.symm y, h (by simpa using hy), e.apply_symm_apply y⟩,
    fun h x hx ↦ by obtain ⟨y, hy, hey⟩ := h hx; exact e.injective hey ▸ hy⟩

end CoordinateBridge

section BoundedRankClosed

variable {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U] [FiniteDimensional k W]

/-- For finite-dimensional `U` and `W`, `{L : U →ₗ[k] W | finrank (range L) ≤ r}` is closed. -/
theorem vecZariskiClosure_isClosed_finrank_range_le (r : ℕ) :
    (vecZariskiClosure k).IsClosed {L : U →ₗ[k] W | Module.finrank k (LinearMap.range L) ≤ r} := by
  let bU := Module.finBasis k U; let bW := Module.finBasis k W
  let m := Fin (Module.finrank k W); let n := Fin (Module.finrank k U)
  let eMat : (U →ₗ[k] W) ≃ₗ[k] Matrix m n k := LinearMap.toMatrix bU bW
  let eFun : Matrix m n k ≃ₗ[k] (m × n → k) :=
    { toFun := Function.uncurry, invFun := Function.curry
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := Function.curry_uncurry, right_inv := Function.uncurry_curry }
  let e : (U →ₗ[k] W) ≃ₗ[k] (m × n → k) := eMat.trans eFun
  rw [vecZariskiClosure_isClosed_iff_linearEquiv e]
  let gens : Set (MvPolynomial (m × n) k) :=
    Set.range fun pq : (Fin (r + 1) ↪ m) × (Fin (r + 1) ↪ n) ↦
      ((Matrix.mvPolynomialX m n k).submatrix pq.1 pq.2).det
  let I : Ideal (MvPolynomial (m × n) k) := Ideal.span gens
  have hmem (x : m × n → k) :
      x ∈ MvPolynomial.zeroLocus k I ↔ ∀ P ∈ gens, MvPolynomial.aeval x P = 0 := by
    refine ⟨fun hx P hP ↦ hx P (Ideal.subset_span hP), fun hx ↦ ?_⟩
    have hle : I ≤ MvPolynomial.vanishingIdeal k {x} :=
      Ideal.span_le.2 fun P hP y hy ↦ Set.mem_singleton_iff.1 hy ▸ hx P hP
    exact fun P hP ↦ hle hP x rfl
  suffices hEq :
      e '' {L : U →ₗ[k] W | Module.finrank k (LinearMap.range L) ≤ r} =
        MvPolynomial.zeroLocus k I from hEq ▸ MvPolynomial.zariskiClosure_isClosed_zeroLocus I
  ext x; rw [hmem]; constructor
  · rintro ⟨L, hL, rfl⟩ _ ⟨⟨p, q⟩, rfl⟩
    have hrk : (eMat L).rank ≤ r := by rwa [LinearMap.rank_toMatrix L bU bW]
    rw [show e L = Function.uncurry (eMat L) from rfl, Matrix.aeval_det_submatrix_mvPolynomialX]
    exact (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.1 hrk) p q
  · intro hx; refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    change Module.finrank k (LinearMap.range (e.symm x)) ≤ r
    rw [← LinearMap.rank_toMatrix (e.symm x) bU bW, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro p q
    have heMat : Function.uncurry (eMat (e.symm x)) = x := e.apply_symm_apply x
    rw [← Matrix.aeval_det_submatrix_mvPolynomialX (R := k) (eMat (e.symm x)) p q, heMat]
    exact hx _ ⟨(p, q), rfl⟩

/-- For finite-dimensional `U` and `W`, `{L : U →ₗ[k] W | LinearMap.rank L ≤ r}` is closed. -/
theorem vecZariskiClosure_isClosed_rank_le (r : ℕ) :
    (vecZariskiClosure k).IsClosed {L : U →ₗ[k] W | LinearMap.rank L ≤ r} := by
  have hEq : {L : U →ₗ[k] W | LinearMap.rank L ≤ r} =
      {L : U →ₗ[k] W | Module.finrank k (LinearMap.range L) ≤ r} := by
    ext L; simp [LinearMap.rank, ← Module.finrank_eq_rank]
  exact hEq ▸ vecZariskiClosure_isClosed_finrank_range_le r

end BoundedRankClosed

end VecZariskiClosure

/-! ### Three-way tensors, bilinear maps, flattenings, and rank over commutative rings -/

/-- Three-way tensor space `(V₁ ⊗[k] V₂) ⊗[k] V₃` over a commutative ring `k`. -/
abbrev Tensor3 (k : Type*) [CommRing k] (V₁ V₂ V₃ : Type*)
    [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
    [Module k V₁] [Module k V₂] [Module k V₃] : Type _ :=
  (V₁ ⊗[k] V₂) ⊗[k] V₃

section CommRing

variable {k V V₁ V₂ V₃ V₁' V₂' V₃' V₁'' V₂'' V₃'' W₁ W₂ W₃ U W U' V' W' : Type*} [CommRing k]
  [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃']
  [Module k V₁'] [Module k V₂'] [Module k V₃']
  [AddCommGroup V₁''] [AddCommGroup V₂''] [AddCommGroup V₃'']
  [Module k V₁''] [Module k V₂''] [Module k V₃'']
  [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃]
  [Module k W₁] [Module k W₂] [Module k W₃]
  [AddCommGroup U] [AddCommGroup W] [Module k U] [Module k W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module k U'] [Module k V'] [Module k W']

/-- The pure (decomposable) three-way tensor `(v₁ ⊗ₜ[k] v₂) ⊗ₜ[k] v₃`. -/
def pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) : Tensor3 k V₁ V₂ V₃ := (v₁ ⊗ₜ[k] v₂) ⊗ₜ[k] v₃

theorem pureTensor3_def (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) v₁ v₂ v₃ = (v₁ ⊗ₜ[k] v₂) ⊗ₜ[k] v₃ := (rfl)

/-- Induction principle for three-way tensors generated by `pureTensor3` and addition. -/
@[elab_as_elim]
theorem Tensor3.induction_on {motive : Tensor3 k V₁ V₂ V₃ → Prop} (T : Tensor3 k V₁ V₂ V₃)
    (pure : ∀ v₁ v₂ v₃, motive (pureTensor3 v₁ v₂ v₃))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive T := by
  induction T using TensorProduct.inductionOn with
  | tmul z v₃ =>
    induction z using TensorProduct.inductionOn with
    | tmul v₁ v₂ => exact pure v₁ v₂ v₃
    | add x y hx hy => rw [TensorProduct.add_tmul]; exact add _ _ hx hy
  | add x y hx hy => exact add x y hx hy

theorem pureTensor3_add_left (v₁ v₁' : V₁) (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) (v₁ + v₁') v₂ v₃ = pureTensor3 v₁ v₂ v₃ + pureTensor3 v₁' v₂ v₃ := by
  simp only [pureTensor3_def, TensorProduct.add_tmul]
theorem pureTensor3_add_mid (v₁ : V₁) (v₂ v₂' : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) v₁ (v₂ + v₂') v₃ = pureTensor3 v₁ v₂ v₃ + pureTensor3 v₁ v₂' v₃ := by
  simp only [pureTensor3_def, TensorProduct.tmul_add, TensorProduct.add_tmul]
theorem pureTensor3_add_right (v₁ : V₁) (v₂ : V₂) (v₃ v₃' : V₃) :
    pureTensor3 (k := k) v₁ v₂ (v₃ + v₃') = pureTensor3 v₁ v₂ v₃ + pureTensor3 v₁ v₂ v₃' := by
  simp only [pureTensor3_def, TensorProduct.tmul_add]
theorem pureTensor3_smul_left (c : k) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) (c • v₁) v₂ v₃ = c • pureTensor3 v₁ v₂ v₃ := by
  simp only [pureTensor3_def, TensorProduct.smul_tmul']
theorem pureTensor3_smul_mid (c : k) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) v₁ (c • v₂) v₃ = c • pureTensor3 v₁ v₂ v₃ := by
  simp only [pureTensor3_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
theorem pureTensor3_smul_right (c : k) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) v₁ v₂ (c • v₃) = c • pureTensor3 v₁ v₂ v₃ := by
  simp only [pureTensor3_def, TensorProduct.tmul_smul]
@[simp] theorem pureTensor3_zero_left (v₂ : V₂) (v₃ : V₃) :
    pureTensor3 (k := k) (0 : V₁) v₂ v₃ = 0 := by simp [pureTensor3_def]
@[simp] theorem pureTensor3_zero_mid (v₁ : V₁) (v₃ : V₃) :
    pureTensor3 (k := k) v₁ (0 : V₂) v₃ = 0 := by simp [pureTensor3_def]
@[simp] theorem pureTensor3_zero_right (v₁ : V₁) (v₂ : V₂) :
    pureTensor3 (k := k) v₁ v₂ (0 : V₃) = 0 := by simp [pureTensor3_def]

/-- A three-way tensor `T` is decomposable if `T = pureTensor3 v₁ v₂ v₃` for some `v₁, v₂, v₃`. -/
def IsDecomposable (T : Tensor3 k V₁ V₂ V₃) : Prop := ∃ v₁ v₂ v₃, T = pureTensor3 v₁ v₂ v₃
theorem isDecomposable_def (T : Tensor3 k V₁ V₂ V₃) :
    IsDecomposable T ↔ ∃ v₁ v₂ v₃, T = pureTensor3 v₁ v₂ v₃ := Iff.rfl
theorem isDecomposable_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    IsDecomposable (pureTensor3 (k := k) v₁ v₂ v₃) := ⟨v₁, v₂, v₃, rfl⟩

/-- Functorial action `F₁ ⊗ F₂ ⊗ F₃` of a triple of linear maps on `Tensor3`. -/
def mapTensor3 (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') :
    Tensor3 k V₁ V₂ V₃ →ₗ[k] Tensor3 k V₁' V₂' V₃' :=
  TensorProduct.map (TensorProduct.map F₁ F₂) F₃

theorem mapTensor3_def (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') :
    mapTensor3 F₁ F₂ F₃ = TensorProduct.map (TensorProduct.map F₁ F₂) F₃ := (rfl)
@[simp] theorem mapTensor3_pureTensor3 (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃')
    (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    mapTensor3 F₁ F₂ F₃ (pureTensor3 v₁ v₂ v₃) = pureTensor3 (F₁ v₁) (F₂ v₂) (F₃ v₃) := (rfl)
@[simp] theorem mapTensor3_id :
    mapTensor3 (LinearMap.id : V₁ →ₗ[k] V₁) (LinearMap.id : V₂ →ₗ[k] V₂)
      (LinearMap.id : V₃ →ₗ[k] V₃) = LinearMap.id := by simp [mapTensor3_def]
@[simp] theorem mapTensor3_comp (G₁ : V₁' →ₗ[k] V₁'') (G₂ : V₂' →ₗ[k] V₂'') (G₃ : V₃' →ₗ[k] V₃'')
    (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') :
    mapTensor3 G₁ G₂ G₃ ∘ₗ mapTensor3 F₁ F₂ F₃ = mapTensor3 (G₁ ∘ₗ F₁) (G₂ ∘ₗ F₂) (G₃ ∘ₗ F₃) := by
  simp [mapTensor3_def, TensorProduct.map_comp]
theorem mapTensor3_mapTensor3 (G₁ : V₁' →ₗ[k] V₁'') (G₂ : V₂' →ₗ[k] V₂'') (G₃ : V₃' →ₗ[k] V₃'')
    (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') (T : Tensor3 k V₁ V₂ V₃) :
    mapTensor3 G₁ G₂ G₃ (mapTensor3 F₁ F₂ F₃ T) =
      mapTensor3 (G₁ ∘ₗ F₁) (G₂ ∘ₗ F₂) (G₃ ∘ₗ F₃) T := by
  rw [← LinearMap.comp_apply, mapTensor3_comp]

/-- Functorial linear equivalence `F₁ ⊗ F₂ ⊗ F₃` induced by three linear equivalences. -/
def equivTensor3 (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂') (F₃ : V₃ ≃ₗ[k] V₃') :
    Tensor3 k V₁ V₂ V₃ ≃ₗ[k] Tensor3 k V₁' V₂' V₃' :=
  TensorProduct.congr (TensorProduct.congr F₁ F₂) F₃
theorem equivTensor3_def (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂') (F₃ : V₃ ≃ₗ[k] V₃') :
    equivTensor3 F₁ F₂ F₃ = TensorProduct.congr (TensorProduct.congr F₁ F₂) F₃ := (rfl)
@[simp] theorem equivTensor3_toLinearMap (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂')
    (F₃ : V₃ ≃ₗ[k] V₃') :
    (equivTensor3 F₁ F₂ F₃).toLinearMap =
      mapTensor3 F₁.toLinearMap F₂.toLinearMap F₃.toLinearMap := (rfl)
theorem equivTensor3_apply (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂') (F₃ : V₃ ≃ₗ[k] V₃')
    (T : Tensor3 k V₁ V₂ V₃) :
    equivTensor3 F₁ F₂ F₃ T = mapTensor3 F₁.toLinearMap F₂.toLinearMap F₃.toLinearMap T := (rfl)
@[simp] theorem equivTensor3_pureTensor3 (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂')
    (F₃ : V₃ ≃ₗ[k] V₃') (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    equivTensor3 F₁ F₂ F₃ (pureTensor3 v₁ v₂ v₃) = pureTensor3 (F₁ v₁) (F₂ v₂) (F₃ v₃) := (rfl)
@[simp] theorem equivTensor3_refl :
    equivTensor3 (LinearEquiv.refl k V₁) (LinearEquiv.refl k V₂) (LinearEquiv.refl k V₃) =
      LinearEquiv.refl k (Tensor3 k V₁ V₂ V₃) := by simp [equivTensor3_def]
@[simp] theorem equivTensor3_symm (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂') (F₃ : V₃ ≃ₗ[k] V₃') :
    (equivTensor3 F₁ F₂ F₃).symm = equivTensor3 F₁.symm F₂.symm F₃.symm := (rfl)
@[simp] theorem equivTensor3_trans (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂') (F₃ : V₃ ≃ₗ[k] V₃')
    (G₁ : V₁' ≃ₗ[k] V₁'') (G₂ : V₂' ≃ₗ[k] V₂'') (G₃ : V₃' ≃ₗ[k] V₃'') :
    (equivTensor3 F₁ F₂ F₃).trans (equivTensor3 G₁ G₂ G₃) =
      equivTensor3 (F₁.trans G₁) (F₂.trans G₂) (F₃.trans G₃) := by
  ext T; simp [equivTensor3_apply, mapTensor3_mapTensor3]

/-- Contraction mapping `T ∈ U^* ⊗ V^* ⊗ W` to `U →ₗ[k] V →ₗ[k] W`, sending `pureTensor3 α β w`
to `u ↦ v ↦ (α u * β v) • w`. -/
def tensorToBilin : Tensor3 k (Module.Dual k U) (Module.Dual k V) W →ₗ[k] (U →ₗ[k] V →ₗ[k] W) :=
  dualTensorHom k U (V →ₗ[k] W) ∘ₗ
    (dualTensorHom k V W).lTensor (Module.Dual k U) ∘ₗ
    (TensorProduct.assoc k (Module.Dual k U) (Module.Dual k V) W).toLinearMap
@[simp] theorem tensorToBilin_pureTensor3 (α : Module.Dual k U) (β : Module.Dual k V) (w : W)
    (u : U) (v : V) :
    tensorToBilin (pureTensor3 α β w) u v = (α u * β v) • w := by
  simp [tensorToBilin, pureTensor3_def, mul_smul]
theorem tensorToBilin_mapTensor3_dualMap (F₁ : U' →ₗ[k] U) (F₂ : V' →ₗ[k] V) (F₃ : W →ₗ[k] W')
    (T : Tensor3 k (Module.Dual k U) (Module.Dual k V) W) (u' : U') (v' : V') :
    tensorToBilin (mapTensor3 (Module.Dual.transpose F₁) (Module.Dual.transpose F₂) F₃ T) u' v' =
      F₃ (tensorToBilin T (F₁ u') (F₂ v')) := by
  induction T using Tensor3.induction_on with
  | pure α β w => simp [Module.Dual.transpose_apply]
  | add x y hx hy => simp [hx, hy]

/-- A bilinear map `φ : V →ₗ[k] V →ₗ[k] V` is unital with two-sided identity `e ∈ V` if
`φ e x = x` and `φ x e = x` for all `x ∈ V`. -/
def IsUnitalBilinWith (φ : V →ₗ[k] V →ₗ[k] V) (e : V) : Prop := ∀ x : V, φ e x = x ∧ φ x e = x
theorem isUnitalBilinWith_def (φ : V →ₗ[k] V →ₗ[k] V) (e : V) :
    IsUnitalBilinWith φ e ↔ ∀ x : V, φ e x = x ∧ φ x e = x := Iff.rfl

/-- A bilinear map `φ : V →ₗ[k] V →ₗ[k] V` is unital if it admits a two-sided identity element. -/
def IsUnitalBilin (φ : V →ₗ[k] V →ₗ[k] V) : Prop := ∃ e : V, IsUnitalBilinWith φ e
theorem isUnitalBilin_def (φ : V →ₗ[k] V →ₗ[k] V) :
    IsUnitalBilin φ ↔ ∃ e : V, IsUnitalBilinWith φ e := Iff.rfl
theorem IsUnitalBilinWith.unique {φ : V →ₗ[k] V →ₗ[k] V} {e₁ e₂ : V}
    (h₁ : IsUnitalBilinWith φ e₁) (h₂ : IsUnitalBilinWith φ e₂) : e₁ = e₂ :=
  (h₂ e₁).2.symm.trans (h₁ e₂).1
theorem isUnitalBilinWith_mul_one {A : Type*} [Ring A] [Algebra k A] :
    IsUnitalBilinWith (LinearMap.mul k A) 1 := fun x ↦ ⟨one_mul x, mul_one x⟩
theorem isUnitalBilin_mul {A : Type*} [Ring A] [Algebra k A] :
    IsUnitalBilin (LinearMap.mul k A) := ⟨1, isUnitalBilinWith_mul_one⟩

section AlgBilin
variable (k)
/-- Multiplication in a `k`-algebra `A` packaged as a `k`-bilinear map `A →ₗ[k] A →ₗ[k] A`. -/
def algMulBilin (A : Type*) [NonUnitalNonAssocSemiring A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] : A →ₗ[k] A →ₗ[k] A := LinearMap.mul k A
theorem algMulBilin_def (A : Type*) [NonUnitalNonAssocSemiring A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] :
    algMulBilin k A = LinearMap.mul k A := (rfl)
/-- Coordinatewise multiplication on `k^r` (`Fin r → k`) as a `k`-bilinear map. -/
def piMulBilin (r : ℕ) : (Fin r → k) →ₗ[k] (Fin r → k) →ₗ[k] (Fin r → k) :=
  algMulBilin k (Fin r → k)
theorem piMulBilin_def (r : ℕ) : piMulBilin k r = algMulBilin k (Fin r → k) := (rfl)
/-- The diagonal unit tensor `∑ i : Fin r, eᵢ ⊗ eᵢ ⊗ eᵢ` in `(Fin r → k)^{\otimes 3}`. -/
def diagTensor (r : ℕ) : Tensor3 k (Fin r → k) (Fin r → k) (Fin r → k) :=
  ∑ i : Fin r, pureTensor3 (Pi.single i 1) (Pi.single i 1) (Pi.single i 1)
theorem diagTensor_def (r : ℕ) :
    diagTensor k r = ∑ i : Fin r, pureTensor3 (Pi.single i 1) (Pi.single i 1) (Pi.single i 1) :=
  (rfl)
@[simp] theorem diagTensor_zero : diagTensor k 0 = 0 := by simp [diagTensor_def]
end AlgBilin

@[simp] theorem algMulBilin_apply {A : Type*} [NonUnitalNonAssocSemiring A] [Module k A]
    [SMulCommClass k A A] [IsScalarTower k A A] (a b : A) : algMulBilin k A a b = a * b := (rfl)
@[simp] theorem piMulBilin_apply {r : ℕ} (x y : Fin r → k) : piMulBilin k r x y = x * y := (rfl)

/-- `(F₁, F₂, F₃)` is a restriction operator witnessing `T' ≤ T` when `T' = (F₁ ⊗ F₂ ⊗ F₃) T`. -/
def IsRestrictionOp (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃)
    (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') : Prop :=
  T' = mapTensor3 F₁ F₂ F₃ T
theorem isRestrictionOp_def (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃)
    (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃') :
    IsRestrictionOp T' T F₁ F₂ F₃ ↔ T' = mapTensor3 F₁ F₂ F₃ T := Iff.rfl

/-- `T'` is a restriction of `T` (`T' ≤ T`) if `T' = (F₁ ⊗ F₂ ⊗ F₃) T` for some linear maps `Fᵢ`. -/
def IsRestriction (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  ∃ (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃'), IsRestrictionOp T' T F₁ F₂ F₃
theorem isRestriction_def (T' : Tensor3 k V₁' V₂' V₃') (T : Tensor3 k V₁ V₂ V₃) :
    IsRestriction T' T ↔ ∃ F₁ F₂ F₃, IsRestrictionOp T' T F₁ F₂ F₃ := Iff.rfl
theorem isRestriction_iff {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃} :
    IsRestriction T' T ↔ ∃ F₁ F₂ F₃, T' = mapTensor3 F₁ F₂ F₃ T := Iff.rfl

/-- Two three-way tensors `T₁` and `T₂` are equivalent (`T₁ ∼ T₂`) if `T₁ ≤ T₂` and `T₂ ≤ T₁`. -/
def IsEquivalent (T₁ : Tensor3 k V₁ V₂ V₃) (T₂ : Tensor3 k W₁ W₂ W₃) : Prop :=
  IsRestriction T₁ T₂ ∧ IsRestriction T₂ T₁
theorem isEquivalent_def (T₁ : Tensor3 k V₁ V₂ V₃) (T₂ : Tensor3 k W₁ W₂ W₃) :
    IsEquivalent T₁ T₂ ↔ IsRestriction T₁ T₂ ∧ IsRestriction T₂ T₁ := Iff.rfl
theorem IsRestriction.refl (T : Tensor3 k V₁ V₂ V₃) : IsRestriction T T :=
  ⟨LinearMap.id, LinearMap.id, LinearMap.id, by simp [IsRestrictionOp]⟩
theorem IsRestriction.trans {T'' : Tensor3 k V₁'' V₂'' V₃''} {T' : Tensor3 k V₁' V₂' V₃'}
    {T : Tensor3 k V₁ V₂ V₃} (h₁ : IsRestriction T'' T') (h₂ : IsRestriction T' T) :
    IsRestriction T'' T := by
  rcases h₁ with ⟨G₁, G₂, G₃, rfl⟩; rcases h₂ with ⟨F₁, F₂, F₃, rfl⟩
  exact ⟨G₁ ∘ₗ F₁, G₂ ∘ₗ F₂, G₃ ∘ₗ F₃, mapTensor3_mapTensor3 G₁ G₂ G₃ F₁ F₂ F₃ T⟩

theorem IsEquivalent.of_equivTensor3 (F₁ : V₁ ≃ₗ[k] W₁) (F₂ : V₂ ≃ₗ[k] W₂) (F₃ : V₃ ≃ₗ[k] W₃)
    (T : Tensor3 k V₁ V₂ V₃) : IsEquivalent (equivTensor3 F₁ F₂ F₃ T) T :=
  ⟨⟨F₁.toLinearMap, F₂.toLinearMap, F₃.toLinearMap, rfl⟩,
    ⟨F₁.symm.toLinearMap, F₂.symm.toLinearMap, F₃.symm.toLinearMap, by
      rw [IsRestrictionOp, ← equivTensor3_apply, ← equivTensor3_symm,
        LinearEquiv.symm_apply_apply]⟩⟩

theorem IsEquivalent.refl (T : Tensor3 k V₁ V₂ V₃) : IsEquivalent T T := ⟨.refl T, .refl T⟩

theorem IsEquivalent.symm {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃}
    (h : IsEquivalent T₁ T₂) : IsEquivalent T₂ T₁ := ⟨h.2, h.1⟩

theorem IsEquivalent.trans {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k V₁' V₂' V₃'}
    {T₃ : Tensor3 k V₁'' V₂'' V₃''} (h₁₂ : IsEquivalent T₁ T₂) (h₂₃ : IsEquivalent T₂ T₃) :
    IsEquivalent T₁ T₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Contraction associating to `M ∈ V₁ ⊗[k] V₂` the map `V₁^* →ₗ[k] V₂` sending `α ↦ (α ⊗ id) M`. -/
def matToLin : (V₁ ⊗[k] V₂) →ₗ[k] (Module.Dual k V₁ →ₗ[k] V₂) :=
  dualTensorHom k (Module.Dual k V₁) V₂ ∘ₗ (Module.Dual.eval k V₁).rTensor V₂

@[simp] theorem matToLin_tmul (v₁ : V₁) (v₂ : V₂) (α : Module.Dual k V₁) :
    matToLin (v₁ ⊗ₜ[k] v₂) α = α v₁ • v₂ := (rfl)

theorem matToLin_map (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (M : V₁ ⊗[k] V₂)
    (α' : Module.Dual k V₁') :
    matToLin (TensorProduct.map F₁ F₂ M) α' = F₂ (matToLin M (Module.Dual.transpose F₁ α')) := by
  induction M using TensorProduct.inductionOn with
  | tmul v₁ v₂ => simp [Module.Dual.transpose_apply]
  | add x y hx hy => simp [hx, hy]

/-- Every binary tensor `M ∈ V₁ ⊗[k] V₂` admits a finite rank-one decomposition. -/
theorem exists_sum_tmul (M : V₁ ⊗[k] V₂) :
    ∃ r : ℕ, ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂), M = ∑ s : Fin r, v₁ s ⊗ₜ[k] v₂ s := by
  induction M using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨r₁, u₁, u₂, rfl⟩; rcases hy with ⟨r₂, w₁, w₂, rfl⟩
    refine ⟨r₁ + r₂, Sum.elim u₁ w₁ ∘ finSumFinEquiv.symm,
      Sum.elim u₂ w₂ ∘ finSumFinEquiv.symm, ?_⟩
    rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]

/-- Rank of a binary tensor `M ∈ V₁ ⊗[k] V₂` as the minimum length of a sum of pure tensors. -/
noncomputable def tensor2Rank (M : V₁ ⊗[k] V₂) : ℕ :=
  sInf {r : ℕ | ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂), M = ∑ s : Fin r, v₁ s ⊗ₜ[k] v₂ s}

theorem tensor2Rank_def (M : V₁ ⊗[k] V₂) :
    tensor2Rank M =
      sInf {r : ℕ | ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂), M = ∑ s : Fin r, v₁ s ⊗ₜ[k] v₂ s} :=
  (rfl)

theorem exists_sum_tmul_tensor2Rank (M : V₁ ⊗[k] V₂) :
    ∃ (v₁ : Fin (tensor2Rank M) → V₁) (v₂ : Fin (tensor2Rank M) → V₂),
      M = ∑ s : Fin (tensor2Rank M), v₁ s ⊗ₜ[k] v₂ s := by
  obtain ⟨r, hr⟩ := exists_sum_tmul M
  exact Nat.sInf_mem (s := {r : ℕ | ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂),
    M = ∑ s : Fin r, v₁ s ⊗ₜ[k] v₂ s}) ⟨r, hr⟩

theorem tensor2Rank_le_iff {M : V₁ ⊗[k] V₂} {r : ℕ} :
    tensor2Rank M ≤ r ↔
      ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂), M = ∑ s : Fin r, v₁ s ⊗ₜ[k] v₂ s := by
  refine ⟨fun hle ↦ ?_, fun hr ↦ Nat.sInf_le hr⟩
  obtain ⟨u₁, u₂, hM⟩ := exists_sum_tmul_tensor2Rank M
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨Sum.elim u₁ 0 ∘ finSumFinEquiv.symm, Sum.elim u₂ 0 ∘ finSumFinEquiv.symm, hM.trans ?_⟩
  symm; rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]

/-- Mode-1 flattening `V₁^* →ₗ[k] V₂ ⊗[k] V₃` of a three-way tensor. -/
def flatten₁ : Tensor3 k V₁ V₂ V₃ →ₗ[k] (Module.Dual k V₁ →ₗ[k] V₂ ⊗[k] V₃) :=
  matToLin ∘ₗ (TensorProduct.assoc k V₁ V₂ V₃).toLinearMap

/-- Mode-2 flattening `V₂^* →ₗ[k] V₁ ⊗[k] V₃` of a three-way tensor. -/
def flatten₂ : Tensor3 k V₁ V₂ V₃ →ₗ[k] (Module.Dual k V₂ →ₗ[k] V₁ ⊗[k] V₃) :=
  matToLin ∘ₗ (TensorProduct.assoc k V₂ V₁ V₃).toLinearMap ∘ₗ
    (TensorProduct.congr (TensorProduct.comm k V₁ V₂) (LinearEquiv.refl k V₃)).toLinearMap

/-- Mode-3 flattening `V₃^* →ₗ[k] V₁ ⊗[k] V₂` of a three-way tensor. -/
def flatten₃ : Tensor3 k V₁ V₂ V₃ →ₗ[k] (Module.Dual k V₃ →ₗ[k] V₁ ⊗[k] V₂) :=
  matToLin ∘ₗ (TensorProduct.comm k (V₁ ⊗[k] V₂) V₃).toLinearMap

@[simp] theorem flatten₁_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (α : Module.Dual k V₁) :
    flatten₁ (pureTensor3 v₁ v₂ v₃) α = α v₁ • (v₂ ⊗ₜ[k] v₃) := (rfl)
@[simp] theorem flatten₂_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (β : Module.Dual k V₂) :
    flatten₂ (pureTensor3 v₁ v₂ v₃) β = β v₂ • (v₁ ⊗ₜ[k] v₃) := (rfl)
@[simp] theorem flatten₃_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) (γ : Module.Dual k V₃) :
    flatten₃ (pureTensor3 v₁ v₂ v₃) γ = γ v₃ • (v₁ ⊗ₜ[k] v₂) := (rfl)

theorem flatten₁_mapTensor3 (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃')
    (T : Tensor3 k V₁ V₂ V₃) (α' : Module.Dual k V₁') :
    flatten₁ (mapTensor3 F₁ F₂ F₃ T) α' =
      TensorProduct.map F₂ F₃ (flatten₁ T (Module.Dual.transpose F₁ α')) := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => simp [Module.Dual.transpose_apply]
  | add x y hx hy => simp [hx, hy]
theorem flatten₂_mapTensor3 (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃')
    (T : Tensor3 k V₁ V₂ V₃) (β' : Module.Dual k V₂') :
    flatten₂ (mapTensor3 F₁ F₂ F₃ T) β' =
      TensorProduct.map F₁ F₃ (flatten₂ T (Module.Dual.transpose F₂ β')) := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => simp [Module.Dual.transpose_apply]
  | add x y hx hy => simp [hx, hy]
theorem flatten₃_mapTensor3 (F₁ : V₁ →ₗ[k] V₁') (F₂ : V₂ →ₗ[k] V₂') (F₃ : V₃ →ₗ[k] V₃')
    (T : Tensor3 k V₁ V₂ V₃) (γ' : Module.Dual k V₃') :
    flatten₃ (mapTensor3 F₁ F₂ F₃ T) γ' =
      TensorProduct.map F₁ F₂ (flatten₃ T (Module.Dual.transpose F₃ γ')) := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => simp [Module.Dual.transpose_apply]
  | add x y hx hy => simp [hx, hy]

theorem tensorToBilin_mapTensor3_eq_flatten₁
    (F₁ : V₁ →ₗ[k] Module.Dual k U) (F₂ : V₂ →ₗ[k] Module.Dual k V) (F₃ : V₃ →ₗ[k] W)
    (T : Tensor3 k V₁ V₂ V₃) (u : U) (v : V) :
    tensorToBilin (mapTensor3 F₁ F₂ F₃ T) u v =
      F₃ (matToLin (flatten₁ T (F₁.flip u)) (F₂.flip v)) := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => simp [mul_smul]
  | add x y hx hy => simp [hx, hy]

theorem tensorToBilin_mapTensor3_eq_flatten₂
    (F₁ : V₁ →ₗ[k] Module.Dual k U) (F₂ : V₂ →ₗ[k] Module.Dual k V) (F₃ : V₃ →ₗ[k] W)
    (T : Tensor3 k V₁ V₂ V₃) (u : U) (v : V) :
    tensorToBilin (mapTensor3 F₁ F₂ F₃ T) u v =
      F₃ (matToLin (flatten₂ T (F₂.flip v)) (F₁.flip u)) := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ =>
    simp only [mapTensor3_pureTensor3, tensorToBilin_pureTensor3, mul_smul, flatten₂_pureTensor3,
      LinearMap.flip_apply, map_smul, LinearMap.smul_apply, matToLin_tmul]
    exact smul_comm _ _ _
  | add x y hx hy => simp [hx, hy]

/-- A three-way tensor `T ∈ V₁ ⊗ V₂ ⊗ V₃` is concise if it does not lie in the image of
`U₁ ⊗ U₂ ⊗ U₃` for any proper triple of submodules `Uᵢ ≤ Vᵢ`. -/
def IsConcise (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  ∀ (U₁ : Submodule k V₁) (U₂ : Submodule k V₂) (U₃ : Submodule k V₃),
    T ∈ LinearMap.range (mapTensor3 U₁.subtype U₂.subtype U₃.subtype) →
      U₁ = ⊤ ∧ U₂ = ⊤ ∧ U₃ = ⊤

theorem isConcise_def (T : Tensor3 k V₁ V₂ V₃) :
    IsConcise T ↔ ∀ (U₁ : Submodule k V₁) (U₂ : Submodule k V₂) (U₃ : Submodule k V₃),
      T ∈ LinearMap.range (mapTensor3 U₁.subtype U₂.subtype U₃.subtype) →
        U₁ = ⊤ ∧ U₂ = ⊤ ∧ U₃ = ⊤ := Iff.rfl

private lemma isConcise_equivTensor3_imp (F₁ : V₁ ≃ₗ[k] W₁) (F₂ : V₂ ≃ₗ[k] W₂)
    (F₃ : V₃ ≃ₗ[k] W₃) {T : Tensor3 k V₁ V₂ V₃} (hT : IsConcise T) :
    IsConcise (equivTensor3 F₁ F₂ F₃ T) := by
  intro U₁ U₂ U₃ ⟨X, hX⟩
  let U₁' := U₁.comap F₁.toLinearMap; let U₂' := U₂.comap F₂.toLinearMap
  let U₃' := U₃.comap F₃.toLinearMap
  let g₁ : U₁ →ₗ[k] U₁' := (F₁.symm.toLinearMap ∘ₗ U₁.subtype).codRestrict U₁' fun u ↦ by
    simp [U₁', u.2]
  let g₂ : U₂ →ₗ[k] U₂' := (F₂.symm.toLinearMap ∘ₗ U₂.subtype).codRestrict U₂' fun u ↦ by
    simp [U₂', u.2]
  let g₃ : U₃ →ₗ[k] U₃' := (F₃.symm.toLinearMap ∘ₗ U₃.subtype).codRestrict U₃' fun u ↦ by
    simp [U₃', u.2]
  have hmem : T ∈ LinearMap.range (mapTensor3 U₁'.subtype U₂'.subtype U₃'.subtype) := by
    refine ⟨mapTensor3 g₁ g₂ g₃ X, ?_⟩; rw [mapTensor3_mapTensor3]
    change mapTensor3 (F₁.symm.toLinearMap ∘ₗ U₁.subtype)
      (F₂.symm.toLinearMap ∘ₗ U₂.subtype) (F₃.symm.toLinearMap ∘ₗ U₃.subtype) X = T
    rw [← mapTensor3_mapTensor3, hX, ← equivTensor3_apply, ← equivTensor3_symm,
      LinearEquiv.symm_apply_apply]
  obtain ⟨h₁, h₂, h₃⟩ := hT U₁' U₂' U₃' hmem
  exact ⟨eq_top_iff.2 fun b _ ↦ by simpa [U₁'] using (h₁ ▸ Submodule.mem_top : F₁.symm b ∈ U₁'),
    eq_top_iff.2 fun b _ ↦ by simpa [U₂'] using (h₂ ▸ Submodule.mem_top : F₂.symm b ∈ U₂'),
    eq_top_iff.2 fun b _ ↦ by simpa [U₃'] using (h₃ ▸ Submodule.mem_top : F₃.symm b ∈ U₃')⟩

theorem isConcise_equivTensor3_iff (F₁ : V₁ ≃ₗ[k] W₁) (F₂ : V₂ ≃ₗ[k] W₂) (F₃ : V₃ ≃ₗ[k] W₃)
    (T : Tensor3 k V₁ V₂ V₃) : IsConcise (equivTensor3 F₁ F₂ F₃ T) ↔ IsConcise T :=
  ⟨fun h ↦ by
      have h' := isConcise_equivTensor3_imp F₁.symm F₂.symm F₃.symm h
      rwa [← equivTensor3_symm, LinearEquiv.symm_apply_apply] at h',
    isConcise_equivTensor3_imp F₁ F₂ F₃⟩

/-- `T` admits a polyadic decomposition of length `r` if `T` is a sum of `r` pure tensors. -/
def HasPolyadicDecomp (T : Tensor3 k V₁ V₂ V₃) (r : ℕ) : Prop :=
  ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂) (v₃ : Fin r → V₃),
    T = ∑ s : Fin r, pureTensor3 (v₁ s) (v₂ s) (v₃ s)

theorem hasPolyadicDecomp_def (T : Tensor3 k V₁ V₂ V₃) (r : ℕ) :
    HasPolyadicDecomp T r ↔
      ∃ (v₁ : Fin r → V₁) (v₂ : Fin r → V₂) (v₃ : Fin r → V₃),
        T = ∑ s : Fin r, pureTensor3 (v₁ s) (v₂ s) (v₃ s) := Iff.rfl

theorem exists_hasPolyadicDecomp (T : Tensor3 k V₁ V₂ V₃) : ∃ r, HasPolyadicDecomp T r := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => exact ⟨1, fun _ ↦ v₁, fun _ ↦ v₂, fun _ ↦ v₃, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨r₁, u₁, u₂, u₃, rfl⟩; rcases hy with ⟨r₂, w₁, w₂, w₃, rfl⟩
    refine ⟨r₁ + r₂, Sum.elim u₁ w₁ ∘ finSumFinEquiv.symm,
      Sum.elim u₂ w₂ ∘ finSumFinEquiv.symm, Sum.elim u₃ w₃ ∘ finSumFinEquiv.symm, ?_⟩
    rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]

theorem HasPolyadicDecomp.mono {T : Tensor3 k V₁ V₂ V₃} {r r' : ℕ}
    (h : HasPolyadicDecomp T r) (hrr' : r ≤ r') : HasPolyadicDecomp T r' := by
  rcases h with ⟨u₁, u₂, u₃, hT⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrr'
  refine ⟨Sum.elim u₁ 0 ∘ finSumFinEquiv.symm, Sum.elim u₂ 0 ∘ finSumFinEquiv.symm,
    Sum.elim u₃ 0 ∘ finSumFinEquiv.symm, hT.trans ?_⟩
  symm; rw [← finSumFinEquiv.sum_comp]; simp [Fintype.sum_sum_type]

/-- Rank `R(T)` of a three-way tensor `T` as the minimum length of a polyadic decomposition. -/
noncomputable def tensorRank (T : Tensor3 k V₁ V₂ V₃) : ℕ := sInf {r : ℕ | HasPolyadicDecomp T r}

theorem tensorRank_def (T : Tensor3 k V₁ V₂ V₃) :
    tensorRank T = sInf {r : ℕ | HasPolyadicDecomp T r} := (rfl)

theorem hasPolyadicDecomp_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    HasPolyadicDecomp T (tensorRank T) := by
  obtain ⟨r, hr⟩ := exists_hasPolyadicDecomp T
  exact Nat.sInf_mem (s := {r : ℕ | HasPolyadicDecomp T r}) ⟨r, hr⟩

theorem tensorRank_le_iff {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    tensorRank T ≤ r ↔ HasPolyadicDecomp T r :=
  ⟨(hasPolyadicDecomp_tensorRank T).mono, fun h ↦ Nat.sInf_le h⟩

@[simp] theorem tensorRank_zero : tensorRank (0 : Tensor3 k V₁ V₂ V₃) = 0 :=
  Nat.eq_zero_of_le_zero <| tensorRank_le_iff.2 ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, by simp⟩

@[simp] theorem tensorRank_eq_zero_iff {T : Tensor3 k V₁ V₂ V₃} : tensorRank T = 0 ↔ T = 0 :=
  ⟨fun h ↦ by obtain ⟨_, _, _, hT⟩ := tensorRank_le_iff.1 h.le; simpa using hT,
    fun h ↦ h ▸ tensorRank_zero⟩

theorem tensorRank_pureTensor3_le_one (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    tensorRank (pureTensor3 (k := k) v₁ v₂ v₃) ≤ 1 :=
  tensorRank_le_iff.2 ⟨fun _ ↦ v₁, fun _ ↦ v₂, fun _ ↦ v₃, by simp⟩

/-- Restriction does not increase tensor rank. -/
theorem IsRestriction.tensorRank_le {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (h : IsRestriction T' T) : tensorRank T' ≤ tensorRank T := by
  rcases h with ⟨F₁, F₂, F₃, hF⟩; rw [isRestrictionOp_def] at hF
  obtain ⟨v₁, v₂, v₃, hT⟩ := hasPolyadicDecomp_tensorRank T
  refine tensorRank_le_iff.2 ⟨fun s ↦ F₁ (v₁ s), fun s ↦ F₂ (v₂ s), fun s ↦ F₃ (v₃ s), ?_⟩
  rw [hF, show mapTensor3 F₁ F₂ F₃ T =
    mapTensor3 F₁ F₂ F₃ (∑ s, pureTensor3 (v₁ s) (v₂ s) (v₃ s)) from congrArg _ hT, map_sum]
  simp

/-- Equivalent tensors have equal tensor rank. -/
theorem IsEquivalent.tensorRank_eq {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃}
    (h : IsEquivalent T₁ T₂) : tensorRank T₁ = tensorRank T₂ :=
  le_antisymm h.1.tensorRank_le h.2.tensorRank_le

@[simp] theorem tensorRank_equivTensor3 (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂')
    (F₃ : V₃ ≃ₗ[k] V₃') (T : Tensor3 k V₁ V₂ V₃) :
    tensorRank (equivTensor3 F₁ F₂ F₃ T) = tensorRank T :=
  (IsEquivalent.of_equivTensor3 F₁ F₂ F₃ T).tensorRank_eq

/-- `R(T) ≤ r` if and only if `T` is a restriction of `diagTensor k r`. -/
theorem tensorRank_le_iff_isRestriction_diagTensor {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    tensorRank T ≤ r ↔ IsRestriction T (diagTensor k r) := by
  rw [tensorRank_le_iff]
  refine ⟨fun ⟨v₁, v₂, v₃, hT⟩ ↦ ⟨Fintype.linearCombination k v₁, Fintype.linearCombination k v₂,
      Fintype.linearCombination k v₃, by rw [IsRestrictionOp, hT, diagTensor_def, map_sum]; simp⟩,
    fun ⟨F₁, F₂, F₃, hT⟩ ↦ ⟨fun i ↦ F₁ (Pi.single i 1), fun i ↦ F₂ (Pi.single i 1),
      fun i ↦ F₃ (Pi.single i 1), by
        rw [IsRestrictionOp, diagTensor_def, map_sum] at hT; simpa using hT⟩⟩

end CommRing

/-! ### Structural equivalences, conciseness, and border rank over fields -/

section Field

variable {k V V₁ V₂ V₃ V₁' V₂' V₃' W₁ W₂ W₃ U W U' V' W' : Type*} [Field k]
  [AddCommGroup V] [Module k V]
  [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
  [Module k V₁] [Module k V₂] [Module k V₃]
  [AddCommGroup V₁'] [AddCommGroup V₂'] [AddCommGroup V₃']
  [Module k V₁'] [Module k V₂'] [Module k V₃']
  [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W₃]
  [Module k W₁] [Module k W₂] [Module k W₃]
  [AddCommGroup U] [AddCommGroup W] [Module k U] [Module k W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module k U'] [Module k V'] [Module k W']

/-- Over a field `k` with `U` and `V` finite-dimensional, `tensorToBilin` is bijective. -/
theorem tensorToBilin_bijective [FiniteDimensional k U] [FiniteDimensional k V] :
    Function.Bijective (tensorToBilin (k := k) (U := U) (V := V) (W := W)) := by
  let E := (TensorProduct.assoc k (Module.Dual k U) (Module.Dual k V) W).trans
    ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k U))
      (dualTensorHomEquiv k V W)).trans (dualTensorHomEquiv k U (V →ₗ[k] W)))
  have heq : (tensorToBilin (k := k) (U := U) (V := V) (W := W) : _ → _) = ⇑E := by
    ext T u v; rfl
  rw [heq]; exact E.bijective

/-- Linear equivalence sending `φ : U →ₗ[k] V →ₗ[k] W` to its tensor in `U^* ⊗ V^* ⊗ W`. -/
noncomputable def bilinEquivTensor [FiniteDimensional k U] [FiniteDimensional k V] :
    (U →ₗ[k] V →ₗ[k] W) ≃ₗ[k] Tensor3 k (Module.Dual k U) (Module.Dual k V) W :=
  (LinearEquiv.ofBijective tensorToBilin tensorToBilin_bijective).symm

@[simp] theorem bilinEquivTensor_symm_apply [FiniteDimensional k U] [FiniteDimensional k V]
    (T : Tensor3 k (Module.Dual k U) (Module.Dual k V) W) :
    bilinEquivTensor.symm T = tensorToBilin T := (rfl)

@[simp] theorem tensorToBilin_bilinEquivTensor [FiniteDimensional k U] [FiniteDimensional k V]
    (φ : U →ₗ[k] V →ₗ[k] W) : tensorToBilin (bilinEquivTensor φ) = φ :=
  (LinearEquiv.ofBijective tensorToBilin tensorToBilin_bijective).apply_symm_apply φ

@[simp] theorem bilinEquivTensor_tensorToBilin [FiniteDimensional k U] [FiniteDimensional k V]
    (T : Tensor3 k (Module.Dual k U) (Module.Dual k V) W) :
    bilinEquivTensor (tensorToBilin T) = T :=
  (LinearEquiv.ofBijective tensorToBilin tensorToBilin_bijective).symm_apply_apply T

theorem mapTensor3_dualMap_bilinEquivTensor [FiniteDimensional k U] [FiniteDimensional k V]
    [FiniteDimensional k U'] [FiniteDimensional k V']
    (F₁ : U' →ₗ[k] U) (F₂ : V' →ₗ[k] V) (F₃ : W →ₗ[k] W') (φ : U →ₗ[k] V →ₗ[k] W) :
    mapTensor3 (Module.Dual.transpose F₁) (Module.Dual.transpose F₂) F₃ (bilinEquivTensor φ) =
      bilinEquivTensor ((φ.compl₁₂ F₁ F₂).compr₂ F₃) := by
  apply tensorToBilin_bijective.injective
  ext u' v'; simp [tensorToBilin_mapTensor3_dualMap]

variable (k) in
/-- Structure tensor in `A^* ⊗ A^* ⊗ A` of a finite-dimensional `k`-algebra `A`. -/
noncomputable def algTensor (A : Type*) [NonUnitalNonAssocRing A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] [FiniteDimensional k A] :
    Tensor3 k (Module.Dual k A) (Module.Dual k A) A := bilinEquivTensor (algMulBilin k A)
variable (k) in
theorem algTensor_def (A : Type*) [NonUnitalNonAssocRing A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] [FiniteDimensional k A] :
    algTensor k A = bilinEquivTensor (algMulBilin k A) := (rfl)
@[simp] theorem tensorToBilin_algTensor {A : Type*} [NonUnitalNonAssocRing A]
    [Module k A] [SMulCommClass k A A] [IsScalarTower k A A] [FiniteDimensional k A] :
    tensorToBilin (algTensor k A) = algMulBilin k A := tensorToBilin_bilinEquivTensor _

variable (k) in
/-- Structure tensor of the coordinatewise product algebra `k^r` (`Fin r → k`). -/
noncomputable def piAlgTensor (r : ℕ) :
    Tensor3 k (Module.Dual k (Fin r → k)) (Module.Dual k (Fin r → k)) (Fin r → k) :=
  algTensor k (Fin r → k)
variable (k) in
theorem piAlgTensor_def (r : ℕ) : piAlgTensor k r = algTensor k (Fin r → k) := (rfl)
@[simp] theorem tensorToBilin_piAlgTensor (r : ℕ) :
    tensorToBilin (piAlgTensor k r) = piMulBilin k r := tensorToBilin_bilinEquivTensor _

variable (k) in
/-- Explicit pure-tensor expansion of `piAlgTensor k r`. -/
theorem piAlgTensor_eq_sum (r : ℕ) :
    piAlgTensor k r =
      ∑ i : Fin r, pureTensor3 (LinearMap.proj i) (LinearMap.proj i) (Pi.single i (1 : k)) := by
  apply tensorToBilin_bijective.injective
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun j ↦ ?_
  simp [map_sum, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]

theorem matToLin_bijective [FiniteDimensional k V₁] :
    Function.Bijective (matToLin (k := k) (V₁ := V₁) (V₂ := V₂)) := by
  let E := (TensorProduct.congr (Module.evalEquiv k V₁) (LinearEquiv.refl k V₂)).trans
    (dualTensorHomEquiv k (Module.Dual k V₁) V₂)
  have heq : (matToLin (k := k) (V₁ := V₁) (V₂ := V₂) : _ → _) = ⇑E := by ext M α; rfl
  rw [heq]; exact E.bijective
theorem flatten₁_bijective [FiniteDimensional k V₁] :
    Function.Bijective (flatten₁ (k := k) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  matToLin_bijective.comp (TensorProduct.assoc k V₁ V₂ V₃).bijective
theorem flatten₂_bijective [FiniteDimensional k V₂] :
    Function.Bijective (flatten₂ (k := k) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  matToLin_bijective.comp <| (TensorProduct.assoc k V₂ V₁ V₃).bijective.comp
    (TensorProduct.congr (TensorProduct.comm k V₁ V₂) (LinearEquiv.refl k V₃)).bijective
theorem flatten₃_bijective [FiniteDimensional k V₃] :
    Function.Bijective (flatten₃ (k := k) (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  matToLin_bijective.comp (TensorProduct.comm k (V₁ ⊗[k] V₂) V₃).bijective

/-- Over a field `k` with `V₁, V₂` finite-dimensional, `tensor2Rank M` equals
`Module.finrank k (LinearMap.range (matToLin M))`. -/
theorem tensor2Rank_eq_finrank_range_matToLin [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    (M : V₁ ⊗[k] V₂) :
    tensor2Rank M = Module.finrank k (LinearMap.range (matToLin M)) := by
  apply le_antisymm
  · set d := Module.finrank k (LinearMap.range (matToLin M))
    let b := Module.finBasis k (LinearMap.range (matToLin M))
    let w : Fin d → V₂ := fun s ↦ (b s : V₂)
    let u : Fin d → V₁ := fun s ↦
      (Module.evalEquiv k V₁).symm ((b.coord s) ∘ₗ (matToLin M).rangeRestrict)
    refine tensor2Rank_le_iff.2 ⟨u, w, matToLin_bijective.injective ?_⟩
    ext α
    have hα (s : Fin d) : α (u s) = b.coord s ((matToLin M).rangeRestrict α) := by simp [u]
    simp only [map_sum, LinearMap.sum_apply, matToLin_tmul, hα, w, ← Submodule.coe_smul_of_tower,
      ← Submodule.coe_sum, Module.Basis.coord_apply]
    exact (congrArg Subtype.val (b.sum_repr ((matToLin M).rangeRestrict α))).symm
  · obtain ⟨v₁, v₂, hM⟩ := exists_sum_tmul_tensor2Rank M
    have hle : LinearMap.range (matToLin M) ≤ Submodule.span k (Set.range v₂) := by
      rintro _ ⟨α, rfl⟩
      rw [show matToLin M α = matToLin (∑ s, v₁ s ⊗ₜ[k] v₂ s) α from congrArg (matToLin · α) hM,
        map_sum, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
    exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card v₂).trans (by simp))

/-- Over a field `k` with `V₁, V₂` finite-dimensional, `(tensor2Rank M : Cardinal)` equals
`LinearMap.rank (matToLin M)`. -/
theorem tensor2Rank_eq_rank_matToLin [FiniteDimensional k V₁] [FiniteDimensional k V₂]
    (M : V₁ ⊗[k] V₂) :
    (tensor2Rank M : Cardinal) = LinearMap.rank (matToLin M) := by
  rw [tensor2Rank_eq_finrank_range_matToLin, LinearMap.rank, Module.finrank_eq_rank]

private def swap₁₂Tensor3 : Tensor3 k V₁ V₂ V₃ ≃ₗ[k] Tensor3 k V₂ V₁ V₃ :=
  TensorProduct.congr (TensorProduct.comm k V₁ V₂) (LinearEquiv.refl k V₃)

private def swap₁₃Tensor3 : Tensor3 k V₁ V₂ V₃ ≃ₗ[k] Tensor3 k V₃ V₂ V₁ :=
  (TensorProduct.comm k (V₁ ⊗[k] V₂) V₃).trans <|
    (TensorProduct.congr (LinearEquiv.refl k V₃) (TensorProduct.comm k V₁ V₂)).trans <|
      (TensorProduct.assoc k V₃ V₂ V₁).symm

private theorem swap₁₂Tensor3_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    swap₁₂Tensor3 (k := k) (pureTensor3 v₁ v₂ v₃) = pureTensor3 v₂ v₁ v₃ := rfl

private theorem swap₁₃Tensor3_pureTensor3 (v₁ : V₁) (v₂ : V₂) (v₃ : V₃) :
    swap₁₃Tensor3 (k := k) (pureTensor3 v₁ v₂ v₃) = pureTensor3 v₃ v₂ v₁ := rfl

private theorem tensorRank_swap₁₂Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    tensorRank (swap₁₂Tensor3 T) = tensorRank T := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; simp only [tensorRank_le_iff]
  exact ⟨fun ⟨v₂, v₁, v₃, h⟩ ↦ ⟨v₁, v₂, v₃, swap₁₂Tensor3.injective
      (by simpa [map_sum, swap₁₂Tensor3_pureTensor3] using h)⟩,
    fun ⟨v₁, v₂, v₃, h⟩ ↦ ⟨v₂, v₁, v₃,
      by simpa [map_sum, swap₁₂Tensor3_pureTensor3] using congrArg swap₁₂Tensor3 h⟩⟩

private theorem tensorRank_swap₁₃Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    tensorRank (swap₁₃Tensor3 T) = tensorRank T := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; simp only [tensorRank_le_iff]
  exact ⟨fun ⟨v₃, v₂, v₁, h⟩ ↦ ⟨v₁, v₂, v₃, swap₁₃Tensor3.injective
      (by simpa [map_sum, swap₁₃Tensor3_pureTensor3] using h)⟩,
    fun ⟨v₁, v₂, v₃, h⟩ ↦ ⟨v₃, v₂, v₁,
      by simpa [map_sum, swap₁₃Tensor3_pureTensor3] using congrArg swap₁₃Tensor3 h⟩⟩

private theorem flatten₁_swap₁₂Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    flatten₁ (swap₁₂Tensor3 T) = flatten₂ T := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => ext β; simp [swap₁₂Tensor3_pureTensor3]
  | add x y hx hy => simp [hx, hy]

private theorem flatten₁_swap₁₃Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    (TensorProduct.comm k V₂ V₁).toLinearMap ∘ₗ flatten₁ (swap₁₃Tensor3 T) = flatten₃ T := by
  induction T using Tensor3.induction_on with
  | pure v₁ v₂ v₃ => ext γ; simp [swap₁₃Tensor3_pureTensor3]
  | add x y hx hy =>
    ext γ; simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, hx, hy]

private lemma finiteDimensional_range_flatten₁ (T : Tensor3 k V₁ V₂ V₃) :
    FiniteDimensional k (LinearMap.range (flatten₁ T)) ∧
      Module.finrank k (LinearMap.range (flatten₁ T)) ≤ tensorRank T := by
  obtain ⟨v₁, v₂, v₃, hT⟩ := hasPolyadicDecomp_tensorRank T
  let f : Fin (tensorRank T) → V₂ ⊗[k] V₃ := fun s ↦ v₂ s ⊗ₜ[k] v₃ s
  let S := Submodule.span k (Set.range f)
  have : FiniteDimensional k S := FiniteDimensional.span_of_finite k (Set.finite_range f)
  have hle : LinearMap.range (flatten₁ T) ≤ S := by
    rintro _ ⟨α, rfl⟩
    rw [show flatten₁ T α = flatten₁ (∑ s, pureTensor3 (v₁ s) (v₂ s) (v₃ s)) α from
      congrArg (flatten₁ · α) hT, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
  exact ⟨.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)).trans
      ((finrank_range_le_card f).trans (by simp))⟩

/-- Mode-1 flattening rank (`finrank` of range) is bounded above by tensor rank. -/
theorem finrank_range_flatten₁_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₁ T)) ≤ tensorRank T :=
  (finiteDimensional_range_flatten₁ T).2
theorem finrank_range_flatten₂_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₂ T)) ≤ tensorRank T := by
  rw [← flatten₁_swap₁₂Tensor3, ← tensorRank_swap₁₂Tensor3]
  exact finrank_range_flatten₁_le_tensorRank _
theorem finrank_range_flatten₃_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₃ T)) ≤ tensorRank T := by
  rw [← flatten₁_swap₁₃Tensor3, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq (TensorProduct.comm k V₂ V₁), ← tensorRank_swap₁₃Tensor3]
  exact finrank_range_flatten₁_le_tensorRank _

/-- Mode-1 flattening rank (`LinearMap.rank`) is bounded above by `(tensorRank T : Cardinal)`. -/
theorem rank_flatten₁_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₁ T) ≤ tensorRank T := by
  obtain ⟨_, hle⟩ := finiteDimensional_range_flatten₁ T
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]; exact hle
theorem rank_flatten₂_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₂ T) ≤ tensorRank T := by
  rw [← flatten₁_swap₁₂Tensor3, ← tensorRank_swap₁₂Tensor3]; exact rank_flatten₁_le_tensorRank _
theorem rank_flatten₃_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₃ T) ≤ tensorRank T := by
  rw [← flatten₁_swap₁₃Tensor3, LinearMap.rank, LinearMap.range_comp,
    (TensorProduct.comm k V₂ V₁).rank_map_eq, ← LinearMap.rank, ← tensorRank_swap₁₃Tensor3]
  exact rank_flatten₁_le_tensorRank _

variable (k) in
/-- Over a field `k`, `diagTensor k r` is equivalent to `piAlgTensor k r`. -/
theorem diagTensor_isEquivalent_piAlgTensor (r : ℕ) :
    IsEquivalent (diagTensor k r) (piAlgTensor k r) := by
  let b := Pi.basisFun k (Fin r)
  let E := equivTensor3 b.toDualEquiv b.toDualEquiv (LinearEquiv.refl k (Fin r → k))
  have hE : E (diagTensor k r) = piAlgTensor k r := by
    rw [diagTensor_def, piAlgTensor_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : b.toDualEquiv (Pi.single i 1) = LinearMap.proj i :=
      LinearMap.ext fun v ↦ by
        rw [Module.Basis.toDualEquiv_apply, ← Pi.basisFun_apply k (Fin r) i,
          b.toDual_apply_right, Pi.basisFun_repr]
        rfl
    simp [E, hb]
  exact hE ▸ (IsEquivalent.of_equivTensor3 _ _ _ _).symm

/-- Over a field `k`, `R(T) ≤ r` if and only if `T` is a restriction of `piAlgTensor k r`. -/
theorem tensorRank_le_iff_isRestriction_piAlgTensor {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    tensorRank T ≤ r ↔ IsRestriction T (piAlgTensor k r) := by
  rw [tensorRank_le_iff_isRestriction_diagTensor]
  have heq := diagTensor_isEquivalent_piAlgTensor k r
  exact ⟨fun h ↦ h.trans heq.1, fun h ↦ h.trans heq.2⟩

variable (k V₁ V₂ V₃) in
/-- The set `R_r` of all three-way tensors in `Tensor3 k V₁ V₂ V₃` of rank at most `r`. -/
def rankAtMostSet (r : ℕ) : Set (Tensor3 k V₁ V₂ V₃) := {T | tensorRank T ≤ r}
variable (k V₁ V₂ V₃) in
theorem rankAtMostSet_def (r : ℕ) : rankAtMostSet k V₁ V₂ V₃ r = {T | tensorRank T ≤ r} := (rfl)
@[simp] theorem mem_rankAtMostSet_iff {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    T ∈ rankAtMostSet k V₁ V₂ V₃ r ↔ tensorRank T ≤ r := Iff.rfl
theorem rankAtMostSet_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rankAtMostSet k V₁ V₂ V₃ r₁ ⊆ rankAtMostSet k V₁ V₂ V₃ r₂ := fun _ hT ↦ hT.trans h
theorem nonempty_mem_vecZariskiClosure_rankAtMostSet (T : Tensor3 k V₁ V₂ V₃) :
    {r : ℕ | T ∈ vecZariskiClosure k (rankAtMostSet k V₁ V₂ V₃ r)}.Nonempty :=
  ⟨tensorRank T, subset_vecZariskiClosure _ (mem_rankAtMostSet_iff.2 le_rfl)⟩

/-- Border rank `R̲(T)` of a three-way tensor `T`, defined as the smallest `r : ℕ` such that `T`
lies in the Zariski closure of `rankAtMostSet k V₁ V₂ V₃ r`. -/
noncomputable def borderRank (T : Tensor3 k V₁ V₂ V₃) : ℕ :=
  sInf {r : ℕ | T ∈ vecZariskiClosure k (rankAtMostSet k V₁ V₂ V₃ r)}
theorem borderRank_def (T : Tensor3 k V₁ V₂ V₃) :
    borderRank T = sInf {r : ℕ | T ∈ vecZariskiClosure k (rankAtMostSet k V₁ V₂ V₃ r)} := (rfl)
theorem mem_vecZariskiClosure_rankAtMostSet_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    T ∈ vecZariskiClosure k (rankAtMostSet k V₁ V₂ V₃ (borderRank T)) :=
  Nat.sInf_mem (nonempty_mem_vecZariskiClosure_rankAtMostSet T)
theorem borderRank_le_iff {T : Tensor3 k V₁ V₂ V₃} {r : ℕ} :
    borderRank T ≤ r ↔ T ∈ vecZariskiClosure k (rankAtMostSet k V₁ V₂ V₃ r) :=
  ⟨fun h ↦ vecZariskiClosure_mono (rankAtMostSet_mono h)
      (mem_vecZariskiClosure_rankAtMostSet_borderRank T), fun h ↦ Nat.sInf_le h⟩
theorem borderRank_le_tensorRank (T : Tensor3 k V₁ V₂ V₃) : borderRank T ≤ tensorRank T :=
  borderRank_le_iff.2 (subset_vecZariskiClosure _ (mem_rankAtMostSet_iff.2 le_rfl))
@[simp] theorem borderRank_zero : borderRank (0 : Tensor3 k V₁ V₂ V₃) = 0 :=
  Nat.eq_zero_of_le_zero <| (borderRank_le_tensorRank _).trans_eq tensorRank_zero

@[simp] theorem borderRank_eq_zero_iff {T : Tensor3 k V₁ V₂ V₃} : borderRank T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ borderRank_zero⟩
  have hmem := borderRank_le_iff.1 h.le
  have hset : rankAtMostSet k V₁ V₂ V₃ 0 = ({0} : Set (Tensor3 k V₁ V₂ V₃)) := by ext X; simp
  rw [hset, vecZariskiClosure_isClosed_singleton_zero.closure_eq] at hmem
  exact Set.mem_singleton_iff.1 hmem

/-- Restriction does not increase border rank. -/
theorem IsRestriction.borderRank_le {T' : Tensor3 k V₁' V₂' V₃'} {T : Tensor3 k V₁ V₂ V₃}
    (h : IsRestriction T' T) : borderRank T' ≤ borderRank T := by
  rcases h with ⟨F₁, F₂, F₃, rfl⟩; rw [borderRank_le_iff]
  have himg : mapTensor3 F₁ F₂ F₃ '' rankAtMostSet k V₁ V₂ V₃ (borderRank T) ⊆
      rankAtMostSet k V₁' V₂' V₃' (borderRank T) := by
    rintro _ ⟨X, hX, rfl⟩; exact (IsRestriction.tensorRank_le ⟨F₁, F₂, F₃, rfl⟩).trans hX
  exact vecZariskiClosure_mono himg <|
    image_vecZariskiClosure_subset_vecZariskiClosure_image_linearMap (mapTensor3 F₁ F₂ F₃) _
      ⟨T, mem_vecZariskiClosure_rankAtMostSet_borderRank T, rfl⟩

/-- Equivalent tensors have equal border rank. -/
theorem IsEquivalent.borderRank_eq {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃}
    (h : IsEquivalent T₁ T₂) : borderRank T₁ = borderRank T₂ :=
  le_antisymm h.1.borderRank_le h.2.borderRank_le

@[simp] theorem borderRank_equivTensor3 (F₁ : V₁ ≃ₗ[k] V₁') (F₂ : V₂ ≃ₗ[k] V₂')
    (F₃ : V₃ ≃ₗ[k] V₃') (T : Tensor3 k V₁ V₂ V₃) :
    borderRank (equivTensor3 F₁ F₂ F₃ T) = borderRank T :=
  (IsEquivalent.of_equivTensor3 F₁ F₂ F₃ T).borderRank_eq

private theorem borderRank_swap₁₂Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    borderRank (swap₁₂Tensor3 T) = borderRank T := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; rw [borderRank_le_iff, borderRank_le_iff]
  have himg : swap₁₂Tensor3 '' rankAtMostSet k V₁ V₂ V₃ r = rankAtMostSet k V₂ V₁ V₃ r := by
    ext X; refine ⟨by rintro ⟨Y, hY, rfl⟩; simpa [tensorRank_swap₁₂Tensor3] using hY,
      fun hX ↦ ⟨swap₁₂Tensor3.symm X, ?_, swap₁₂Tensor3.apply_symm_apply X⟩⟩
    have := tensorRank_swap₁₂Tensor3 (swap₁₂Tensor3.symm X)
    rw [swap₁₂Tensor3.apply_symm_apply] at this; exact this.symm.trans_le hX
  rw [← himg, vecZariskiClosure_image_linearEquiv]
  exact ⟨fun ⟨Y, hY, hYX⟩ ↦ swap₁₂Tensor3.injective hYX ▸ hY, fun hT ↦ ⟨T, hT, rfl⟩⟩

private theorem borderRank_swap₁₃Tensor3 (T : Tensor3 k V₁ V₂ V₃) :
    borderRank (swap₁₃Tensor3 T) = borderRank T := by
  refine eq_of_forall_ge_iff fun r ↦ ?_; rw [borderRank_le_iff, borderRank_le_iff]
  have himg : swap₁₃Tensor3 '' rankAtMostSet k V₁ V₂ V₃ r = rankAtMostSet k V₃ V₂ V₁ r := by
    ext X; refine ⟨by rintro ⟨Y, hY, rfl⟩; simpa [tensorRank_swap₁₃Tensor3] using hY,
      fun hX ↦ ⟨swap₁₃Tensor3.symm X, ?_, swap₁₃Tensor3.apply_symm_apply X⟩⟩
    have := tensorRank_swap₁₃Tensor3 (swap₁₃Tensor3.symm X)
    rw [swap₁₃Tensor3.apply_symm_apply] at this; exact this.symm.trans_le hX
  rw [← himg, vecZariskiClosure_image_linearEquiv]
  exact ⟨fun ⟨Y, hY, hYX⟩ ↦ swap₁₃Tensor3.injective hYX ▸ hY, fun hT ↦ ⟨T, hT, rfl⟩⟩

private lemma dualAnnihilator_sub_proj_mem (U C : Submodule k V) (hC : IsCompl U C)
    (α : Module.Dual k V) :
    α - Module.Dual.transpose (U.subtype ∘ₗ U.projectionOnto C hC) α ∈ U.dualAnnihilator :=
  (Submodule.mem_dualAnnihilator _).2 fun _ hu ↦ by
    simp [Module.Dual.transpose_apply, Submodule.projectionOnto_apply_of_mem_left hC hu]

private lemma transpose_subtype_eq_zero {U : Submodule k V} {α : Module.Dual k V}
    (hα : α ∈ U.dualAnnihilator) : Module.Dual.transpose U.subtype α = 0 :=
  LinearMap.ext fun u ↦ (Submodule.mem_dualAnnihilator α).1 hα u.1 u.2

private lemma ker_eq_bot_iff_finrank_range_eq [FiniteDimensional k V]
    (f : Module.Dual k V →ₗ[k] W) :
    LinearMap.ker f = ⊥ ↔ Module.finrank k (LinearMap.range f) = Module.finrank k V := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [Subspace.dual_finrank_eq] at h; rw [← Submodule.finrank_eq_zero (R := k)]; omega

private lemma exists_equiv_dualMap_eq_comp [FiniteDimensional k V] [FiniteDimensional k W]
    (hVW : Module.finrank k V = Module.finrank k W) (A : Module.Dual k W →ₗ[k] U) (G : W →ₗ[k] V)
    (hrk : Module.finrank k (LinearMap.range A) ≤
      Module.finrank k (LinearMap.range (A ∘ₗ Module.Dual.transpose G))) :
    ∃ E : W ≃ₗ[k] V, A ∘ₗ Module.Dual.transpose E.toLinearMap = A ∘ₗ Module.Dual.transpose G := by
  let B := Module.Dual.transpose G
  have hle : LinearMap.range (A ∘ₗ B) ≤ LinearMap.range A := by
    rw [LinearMap.range_comp]; exact LinearMap.map_le_range
  have hrng : LinearMap.range (A ∘ₗ B) = LinearMap.range A :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) hrk)
  have hker_dim :
      Module.finrank k (LinearMap.ker (A ∘ₗ B)) = Module.finrank k (LinearMap.ker A) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (A ∘ₗ B)
    have h2 := LinearMap.finrank_range_add_finrank_ker A
    rw [Subspace.dual_finrank_eq] at h1 h2; rw [hrng, hVW] at h1; omega
  set K' := LinearMap.ker (A ∘ₗ B); set K := LinearMap.ker A
  obtain ⟨S', hS'⟩ := K'.exists_isCompl
  have hinjS' : Function.Injective (B ∘ₗ S'.subtype) := fun x y hxy ↦ by
    have hd : (x - y : S').1 ∈ K' ⊓ S' := ⟨by
      simp [K', LinearMap.mem_ker, map_sub, show B x.1 = B y.1 from hxy], (x - y).2⟩
    exact Subtype.ext <| sub_eq_zero.1 ((Submodule.mem_bot k).1 (hS'.inf_eq_bot ▸ hd))
  have hdisj : Disjoint K (S'.map B) := Submodule.disjoint_def.2 fun _ hzK hzS ↦ by
    rcases hzS with ⟨y, hyS, rfl⟩
    have hy : y ∈ K' ⊓ S' := ⟨LinearMap.mem_ker.2 (LinearMap.mem_ker.1 hzK), hyS⟩
    simp [(Submodule.mem_bot k).1 (hS'.inf_eq_bot ▸ hy)]
  have hdimK : Module.finrank k (Module.Dual k W) ≤
      Module.finrank k K + Module.finrank k (S'.map B) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K' S'
    rw [hS'.sup_eq_top, hS'.inf_eq_bot, finrank_top, finrank_bot, Subspace.dual_finrank_eq] at h1
    have hBS' : Module.finrank k (S'.map B) = Module.finrank k S' := by
      rw [show S'.map B = LinearMap.range (B ∘ₗ S'.subtype) by
        rw [LinearMap.range_comp, Submodule.range_subtype], LinearMap.finrank_range_of_inj hinjS']
    rw [Subspace.dual_finrank_eq]; omega
  have hcomplK : IsCompl K (S'.map B) := (Submodule.isCompl_iff_disjoint K _ hdimK).2 hdisj
  let eK : K' ≃ₗ[k] K := LinearEquiv.ofFinrankEq K' K hker_dim
  let eS : S' ≃ₗ[k] S'.map B := (LinearEquiv.ofInjective (B ∘ₗ S'.subtype) hinjS').trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
  let B' : Module.Dual k V ≃ₗ[k] Module.Dual k W :=
    (Submodule.prodEquivOfIsCompl K' S' hS').symm.trans
      ((eK.prodCongr eS).trans (Submodule.prodEquivOfIsCompl K (S'.map B) hcomplK))
  have hAB' : A ∘ₗ B'.toLinearMap = A ∘ₗ B := LinearMap.ext fun α ↦ by
    obtain ⟨⟨k', s'⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl K' S' hS').surjective α
    have hb : B' ((Submodule.prodEquivOfIsCompl K' S' hS') (k', s')) = (eK k').1 + B s'.1 := by
      simp [B', eS]
    have ha : ((Submodule.prodEquivOfIsCompl K' S' hS') (k', s')) = k'.1 + s'.1 := rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hb, ha, map_add, map_add,
      LinearMap.mem_ker.1 (eK k').2, LinearMap.mem_ker.1 k'.2, zero_add, zero_add]
    rfl
  let E : W ≃ₗ[k] V := (Module.evalEquiv k W).trans (B'.dualMap.trans (Module.evalEquiv k V).symm)
  have hEd : Module.Dual.transpose E.toLinearMap = B'.toLinearMap := by
    ext α w; simp [E, Module.Dual.transpose_apply]
  exact ⟨E, hEd ▸ hAB'⟩

variable (k V₁ V₂ V₃) in
/-- Format predicate recording finite-dimensionality and dimensions `n₁ × n₂ × n₃` of `Vᵢ`. -/
def HasFormat (n₁ n₂ n₃ : ℕ) : Prop :=
  FiniteDimensional k V₁ ∧ FiniteDimensional k V₂ ∧ FiniteDimensional k V₃ ∧
    Module.finrank k V₁ = n₁ ∧ Module.finrank k V₂ = n₂ ∧ Module.finrank k V₃ = n₃

variable (k V₁ V₂ V₃) in
theorem hasFormat_def (n₁ n₂ n₃ : ℕ) :
    HasFormat k V₁ V₂ V₃ n₁ n₂ n₃ ↔
      FiniteDimensional k V₁ ∧ FiniteDimensional k V₂ ∧ FiniteDimensional k V₃ ∧
        Module.finrank k V₁ = n₁ ∧ Module.finrank k V₂ = n₂ ∧ Module.finrank k V₃ = n₃ := Iff.rfl

/-- A tensor `T` has minimal border rank if it is concise and its border rank equals
`max (dim V₁, dim V₂, dim V₃)`. -/
def HasMinimalBorderRank (T : Tensor3 k V₁ V₂ V₃) : Prop :=
  IsConcise T ∧
    borderRank T = max (Module.finrank k V₁) (max (Module.finrank k V₂) (Module.finrank k V₃))

theorem hasMinimalBorderRank_def (T : Tensor3 k V₁ V₂ V₃) :
    HasMinimalBorderRank T ↔ IsConcise T ∧
      borderRank T = max (Module.finrank k V₁) (max (Module.finrank k V₂) (Module.finrank k V₃)) :=
  Iff.rfl

section FiniteDimensional

variable [FiniteDimensional k V₁] [FiniteDimensional k V₂] [FiniteDimensional k V₃]

@[simp] theorem hasFormat_iff_finrank {n₁ n₂ n₃ : ℕ} :
    HasFormat k V₁ V₂ V₃ n₁ n₂ n₃ ↔
      Module.finrank k V₁ = n₁ ∧ Module.finrank k V₂ = n₂ ∧ Module.finrank k V₃ = n₃ := by
  simp [hasFormat_def, ‹FiniteDimensional k V₁›, ‹FiniteDimensional k V₂›, ‹FiniteDimensional k V₃›]

/-- Over a field `k` with `V₁, V₂, V₃` finite-dimensional, `T` lies in `U₁ ⊗ U₂ ⊗ U₃` iff each
`Uᵢ.dualAnnihilator` lies in `ker (flattenᵢ T)`. -/
theorem mem_range_mapTensor3_subtype_iff (T : Tensor3 k V₁ V₂ V₃)
    (U₁ : Submodule k V₁) (U₂ : Submodule k V₂) (U₃ : Submodule k V₃) :
    T ∈ LinearMap.range (mapTensor3 U₁.subtype U₂.subtype U₃.subtype) ↔
      U₁.dualAnnihilator ≤ LinearMap.ker (flatten₁ T) ∧
      U₂.dualAnnihilator ≤ LinearMap.ker (flatten₂ T) ∧
      U₃.dualAnnihilator ≤ LinearMap.ker (flatten₃ T) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  · subst hS
    exact ⟨fun α hα ↦ by
        simp [LinearMap.mem_ker, flatten₁_mapTensor3, transpose_subtype_eq_zero hα],
      fun β hβ ↦ by simp [LinearMap.mem_ker, flatten₂_mapTensor3, transpose_subtype_eq_zero hβ],
      fun γ hγ ↦ by simp [LinearMap.mem_ker, flatten₃_mapTensor3, transpose_subtype_eq_zero hγ]⟩
  · obtain ⟨C₁, hC₁⟩ := U₁.exists_isCompl
    obtain ⟨C₂, hC₂⟩ := U₂.exists_isCompl
    obtain ⟨C₃, hC₃⟩ := U₃.exists_isCompl
    let p₁ := U₁.projectionOnto C₁ hC₁; let p₂ := U₂.projectionOnto C₂ hC₂
    let p₃ := U₃.projectionOnto C₃ hC₃
    let P₁ := U₁.subtype ∘ₗ p₁; let P₂ := U₂.subtype ∘ₗ p₂; let P₃ := U₃.subtype ∘ₗ p₃
    have hT₁ : mapTensor3 P₁ LinearMap.id LinearMap.id T = T :=
      flatten₁_bijective.injective <| LinearMap.ext fun α ↦ by
        have hk := LinearMap.mem_ker.1 (h₁ (dualAnnihilator_sub_proj_mem U₁ C₁ hC₁ α))
        have heq : flatten₁ T α = flatten₁ T (Module.Dual.transpose P₁ α) :=
          sub_eq_zero.1 (by rwa [map_sub] at hk)
        rw [flatten₁_mapTensor3, TensorProduct.map_id, LinearMap.id_apply, ← heq]
    have hT₂ : mapTensor3 LinearMap.id P₂ LinearMap.id T = T :=
      flatten₂_bijective.injective <| LinearMap.ext fun β ↦ by
        have hk := LinearMap.mem_ker.1 (h₂ (dualAnnihilator_sub_proj_mem U₂ C₂ hC₂ β))
        have heq : flatten₂ T β = flatten₂ T (Module.Dual.transpose P₂ β) :=
          sub_eq_zero.1 (by rwa [map_sub] at hk)
        rw [flatten₂_mapTensor3, TensorProduct.map_id, LinearMap.id_apply, ← heq]
    have hT₃ : mapTensor3 LinearMap.id LinearMap.id P₃ T = T :=
      flatten₃_bijective.injective <| LinearMap.ext fun γ ↦ by
        have hk := LinearMap.mem_ker.1 (h₃ (dualAnnihilator_sub_proj_mem U₃ C₃ hC₃ γ))
        have heq : flatten₃ T γ = flatten₃ T (Module.Dual.transpose P₃ γ) :=
          sub_eq_zero.1 (by rwa [map_sub] at hk)
        rw [flatten₃_mapTensor3, TensorProduct.map_id, LinearMap.id_apply, ← heq]
    refine ⟨mapTensor3 p₁ p₂ p₃ T, ?_⟩; rw [mapTensor3_mapTensor3]
    calc
      mapTensor3 P₁ P₂ P₃ T =
          mapTensor3 P₁ P₂ LinearMap.id (mapTensor3 LinearMap.id LinearMap.id P₃ T) := by
        simp [mapTensor3_mapTensor3]
      _ = mapTensor3 P₁ LinearMap.id LinearMap.id
            (mapTensor3 LinearMap.id P₂ LinearMap.id T) := by
        rw [hT₃]; simp [mapTensor3_mapTensor3]
      _ = T := by rw [hT₂, hT₁]

theorem isConcise_iff_ker_flatten_eq_bot {T : Tensor3 k V₁ V₂ V₃} :
    IsConcise T ↔
      LinearMap.ker (flatten₁ T) = ⊥ ∧
      LinearMap.ker (flatten₂ T) = ⊥ ∧
      LinearMap.ker (flatten₃ T) = ⊥ := by
  refine ⟨fun hT ↦ ?_, fun ⟨hk₁, hk₂, hk₃⟩ U₁ U₂ U₃ hmem ↦ ?_⟩
  · have hmem : T ∈ LinearMap.range (mapTensor3
        (LinearMap.ker (flatten₁ T)).dualCoannihilator.subtype
        (LinearMap.ker (flatten₂ T)).dualCoannihilator.subtype
        (LinearMap.ker (flatten₃ T)).dualCoannihilator.subtype) := by
      rw [mem_range_mapTensor3_subtype_iff]
      simp [Subspace.dualCoannihilator_dualAnnihilator_eq]
    obtain ⟨h₁, h₂, h₃⟩ := hT _ _ _ hmem
    exact ⟨by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := k) (V := V₁)
          (W := LinearMap.ker (flatten₁ T)), h₁, Submodule.dualAnnihilator_top],
      by rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := k) (V := V₂)
          (W := LinearMap.ker (flatten₂ T)), h₂, Submodule.dualAnnihilator_top],
      by rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (K := k) (V := V₃)
          (W := LinearMap.ker (flatten₃ T)), h₃, Submodule.dualAnnihilator_top]⟩
  · rw [mem_range_mapTensor3_subtype_iff, hk₁, hk₂, hk₃] at hmem
    exact ⟨Submodule.dualAnnihilator_eq_bot_iff.1 (le_bot_iff.1 hmem.1),
      Submodule.dualAnnihilator_eq_bot_iff.1 (le_bot_iff.1 hmem.2.1),
      Submodule.dualAnnihilator_eq_bot_iff.1 (le_bot_iff.1 hmem.2.2)⟩

theorem isConcise_iff_finrank_range_flatten {T : Tensor3 k V₁ V₂ V₃} :
    IsConcise T ↔
      Module.finrank k (LinearMap.range (flatten₁ T)) = Module.finrank k V₁ ∧
      Module.finrank k (LinearMap.range (flatten₂ T)) = Module.finrank k V₂ ∧
      Module.finrank k (LinearMap.range (flatten₃ T)) = Module.finrank k V₃ := by
  rw [isConcise_iff_ker_flatten_eq_bot, ker_eq_bot_iff_finrank_range_eq,
    ker_eq_bot_iff_finrank_range_eq, ker_eq_bot_iff_finrank_range_eq]

/-- Over a field `k` with `V₁, V₂, V₃` finite-dimensional, `T` is concise iff each mode flattening
has `LinearMap.rank` equal to `Module.finrank k Vᵢ`. -/
theorem isConcise_iff_rank_flatten {T : Tensor3 k V₁ V₂ V₃} :
    IsConcise T ↔
      LinearMap.rank (flatten₁ T) = Module.finrank k V₁ ∧
      LinearMap.rank (flatten₂ T) = Module.finrank k V₂ ∧
      LinearMap.rank (flatten₃ T) = Module.finrank k V₃ := by
  rw [isConcise_iff_finrank_range_flatten]
  simp only [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_inj]

/-- The structural tensor of any unital bilinear map on a finite-dimensional `V` is concise. -/
theorem IsUnitalBilin.isConcise_bilinEquivTensor [FiniteDimensional k V]
    {φ : V →ₗ[k] V →ₗ[k] V} (hφ : IsUnitalBilin φ) :
    IsConcise (bilinEquivTensor φ) := by
  rcases hφ with ⟨e, he⟩; rw [isConcise_iff_ker_flatten_eq_bot]
  set T := bilinEquivTensor φ
  have hT : tensorToBilin T = φ := tensorToBilin_bilinEquivTensor φ
  have hid (x : V) : (LinearMap.id : Module.Dual k V →ₗ[k] Module.Dual k V).flip x =
      Module.evalEquiv k V x := rfl
  refine ⟨(LinearMap.ker (flatten₁ T)).eq_bot_iff.2 fun Ψ hΨ ↦ ?_,
    (LinearMap.ker (flatten₂ T)).eq_bot_iff.2 fun Ψ hΨ ↦ ?_,
    (LinearMap.ker (flatten₃ T)).eq_bot_iff.2 fun γ hγ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (Module.evalEquiv k V).surjective Ψ
    have h1 := (tensorToBilin_mapTensor3_eq_flatten₁
      LinearMap.id LinearMap.id LinearMap.id T u e).symm
    rw [mapTensor3_id, LinearMap.id_apply, LinearMap.id_apply, hid u, hid e, hT,
      LinearMap.mem_ker.1 hΨ, map_zero, LinearMap.zero_apply] at h1
    simp [(he u).2.symm.trans h1.symm]
  · obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective Ψ
    have h2 := (tensorToBilin_mapTensor3_eq_flatten₂
      LinearMap.id LinearMap.id LinearMap.id T e v).symm
    rw [mapTensor3_id, LinearMap.id_apply, LinearMap.id_apply, hid v, hid e, hT,
      LinearMap.mem_ker.1 hΨ, map_zero, LinearMap.zero_apply] at h2
    simp [(he v).1.symm.trans h2.symm]
  · ext v
    have h3 : γ (tensorToBilin T e v) = matToLin (flatten₃ T γ) (Module.evalEquiv k V e) v := by
      induction T using Tensor3.induction_on with
      | pure α β w => simp [mul_assoc, mul_comm (γ w)]
      | add x y hx hy => simp [hx, hy]
    rw [LinearMap.zero_apply, ← (he v).1, ← hT, h3, LinearMap.mem_ker.1 hγ,
      map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Two tensors of equal finite-dimensional format are equivalent if and only if there is a
bijective restriction operator (`equivTensor3 F₁ F₂ F₃`) taking one to the other. -/
theorem isEquivalent_iff_exists_equivTensor3
    [FiniteDimensional k W₁] [FiniteDimensional k W₂] [FiniteDimensional k W₃]
    (h₁ : Module.finrank k V₁ = Module.finrank k W₁)
    (h₂ : Module.finrank k V₂ = Module.finrank k W₂)
    (h₃ : Module.finrank k V₃ = Module.finrank k W₃)
    {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃} :
    IsEquivalent T₁ T₂ ↔
      ∃ (F₁ : W₁ ≃ₗ[k] V₁) (F₂ : W₂ ≃ₗ[k] V₂) (F₃ : W₃ ≃ₗ[k] V₃),
        T₁ = equivTensor3 F₁ F₂ F₃ T₂ := by
  refine ⟨fun ⟨⟨G₁, G₂, G₃, hG⟩, ⟨H₁, H₂, H₃, hH⟩⟩ ↦ ?_,
    fun ⟨F₁, F₂, F₃, h⟩ ↦ h ▸ IsEquivalent.of_equivTensor3 F₁ F₂ F₃ T₂⟩
  rw [isRestrictionOp_def] at hG hH
  have hf₁ : flatten₁ T₁ = TensorProduct.map G₂ G₃ ∘ₗ (flatten₁ T₂ ∘ₗ Module.Dual.transpose G₁) :=
    hG ▸ LinearMap.ext (flatten₁_mapTensor3 G₁ G₂ G₃ T₂)
  have hf₂ : flatten₂ T₁ = TensorProduct.map G₁ G₃ ∘ₗ (flatten₂ T₂ ∘ₗ Module.Dual.transpose G₂) :=
    hG ▸ LinearMap.ext (flatten₂_mapTensor3 G₁ G₂ G₃ T₂)
  have hf₃ : flatten₃ T₁ = TensorProduct.map G₁ G₂ ∘ₗ (flatten₃ T₂ ∘ₗ Module.Dual.transpose G₃) :=
    hG ▸ LinearMap.ext (flatten₃_mapTensor3 G₁ G₂ G₃ T₂)
  have hg₁ : flatten₁ T₂ = TensorProduct.map H₂ H₃ ∘ₗ (flatten₁ T₁ ∘ₗ Module.Dual.transpose H₁) :=
    hH ▸ LinearMap.ext (flatten₁_mapTensor3 H₁ H₂ H₃ T₁)
  have hg₂ : flatten₂ T₂ = TensorProduct.map H₁ H₃ ∘ₗ (flatten₂ T₁ ∘ₗ Module.Dual.transpose H₂) :=
    hH ▸ LinearMap.ext (flatten₂_mapTensor3 H₁ H₂ H₃ T₁)
  have hg₃ : flatten₃ T₂ = TensorProduct.map H₁ H₂ ∘ₗ (flatten₃ T₁ ∘ₗ Module.Dual.transpose H₃) :=
    hH ▸ LinearMap.ext (flatten₃_mapTensor3 H₁ H₂ H₃ T₁)
  obtain ⟨E₁, hE₁⟩ := exists_equiv_dualMap_eq_comp h₁ (flatten₁ T₂) G₁ <| by
    have a : Module.finrank k (LinearMap.range (flatten₁ T₂)) ≤
        Module.finrank k (LinearMap.range (flatten₁ T₁)) := by
      rw [hg₁, LinearMap.range_comp, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono LinearMap.map_le_range)
    exact a.trans (by rw [hf₁, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _)
  obtain ⟨E₂, hE₂⟩ := exists_equiv_dualMap_eq_comp h₂ (flatten₂ T₂) G₂ <| by
    have a : Module.finrank k (LinearMap.range (flatten₂ T₂)) ≤
        Module.finrank k (LinearMap.range (flatten₂ T₁)) := by
      rw [hg₂, LinearMap.range_comp, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono LinearMap.map_le_range)
    exact a.trans (by rw [hf₂, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _)
  obtain ⟨E₃, hE₃⟩ := exists_equiv_dualMap_eq_comp h₃ (flatten₃ T₂) G₃ <| by
    have a : Module.finrank k (LinearMap.range (flatten₃ T₂)) ≤
        Module.finrank k (LinearMap.range (flatten₃ T₁)) := by
      rw [hg₃, LinearMap.range_comp, LinearMap.range_comp]
      exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono LinearMap.map_le_range)
    exact a.trans (by rw [hf₃, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _)
  have hm₁ : mapTensor3 E₁.toLinearMap LinearMap.id LinearMap.id T₂ =
      mapTensor3 G₁ LinearMap.id LinearMap.id T₂ :=
    flatten₁_bijective.injective <| LinearMap.ext fun α ↦ by
      simpa [flatten₁_mapTensor3] using DFunLike.congr_fun hE₁ α
  have hm₂ : mapTensor3 LinearMap.id E₂.toLinearMap LinearMap.id
      (mapTensor3 G₁ LinearMap.id LinearMap.id T₂) =
      mapTensor3 LinearMap.id G₂ LinearMap.id (mapTensor3 G₁ LinearMap.id LinearMap.id T₂) :=
    flatten₂_bijective.injective <| LinearMap.ext fun β ↦ by
      simpa [mapTensor3_mapTensor3, flatten₂_mapTensor3] using
        congrArg (TensorProduct.map G₁ LinearMap.id) (DFunLike.congr_fun hE₂ β)
  have hm₃ : mapTensor3 LinearMap.id LinearMap.id E₃.toLinearMap
      (mapTensor3 G₁ G₂ LinearMap.id T₂) =
      mapTensor3 LinearMap.id LinearMap.id G₃ (mapTensor3 G₁ G₂ LinearMap.id T₂) :=
    flatten₃_bijective.injective <| LinearMap.ext fun γ ↦ by
      simpa [mapTensor3_mapTensor3, flatten₃_mapTensor3] using
        congrArg (TensorProduct.map G₁ G₂) (DFunLike.congr_fun hE₃ γ)
  refine ⟨E₁, E₂, E₃, ?_⟩
  rw [equivTensor3_apply, hG]
  calc
    mapTensor3 G₁ G₂ G₃ T₂ =
        mapTensor3 LinearMap.id LinearMap.id G₃ (mapTensor3 G₁ G₂ LinearMap.id T₂) := by
      simp [mapTensor3_mapTensor3]
    _ = mapTensor3 LinearMap.id LinearMap.id E₃.toLinearMap
          (mapTensor3 LinearMap.id G₂ LinearMap.id
            (mapTensor3 G₁ LinearMap.id LinearMap.id T₂)) := by
      rw [← hm₃]; simp [mapTensor3_mapTensor3]
    _ = mapTensor3 E₁.toLinearMap E₂.toLinearMap E₃.toLinearMap T₂ := by
      rw [← hm₂, ← hm₁]; simp [mapTensor3_mapTensor3]

/-- Mode-1 flattening rank (`finrank` of range) is bounded above by border rank. -/
theorem finrank_range_flatten₁_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₁ T)) ≤ borderRank T := by
  let f : Tensor3 k V₁ V₂ V₃ →ₗ[k] (Module.Dual k V₁ →ₗ[k] V₂ ⊗[k] V₃) := flatten₁
  have hcl := vecZariskiClosure_isClosed_preimage_linearMap f
    (vecZariskiClosure_isClosed_finrank_range_le (borderRank T))
  exact hcl.closure_le_iff.2 (fun X hX ↦ (finrank_range_flatten₁_le_tensorRank X).trans hX)
    (mem_vecZariskiClosure_rankAtMostSet_borderRank T)
theorem finrank_range_flatten₂_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₂ T)) ≤ borderRank T := by
  rw [← flatten₁_swap₁₂Tensor3, ← borderRank_swap₁₂Tensor3]
  exact finrank_range_flatten₁_le_borderRank _
theorem finrank_range_flatten₃_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    Module.finrank k (LinearMap.range (flatten₃ T)) ≤ borderRank T := by
  rw [← flatten₁_swap₁₃Tensor3, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq (TensorProduct.comm k V₂ V₁), ← borderRank_swap₁₃Tensor3]
  exact finrank_range_flatten₁_le_borderRank _

/-- Mode-1 flattening rank (`LinearMap.rank`) is bounded above by `(borderRank T : Cardinal)`. -/
theorem rank_flatten₁_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₁ T) ≤ borderRank T := by
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact finrank_range_flatten₁_le_borderRank T
theorem rank_flatten₂_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₂ T) ≤ borderRank T := by
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact finrank_range_flatten₂_le_borderRank T
theorem rank_flatten₃_le_borderRank (T : Tensor3 k V₁ V₂ V₃) :
    LinearMap.rank (flatten₃ T) ≤ borderRank T := by
  rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact finrank_range_flatten₃_le_borderRank T

/-- The border rank of any concise tensor is at least `max (dim V₁, dim V₂, dim V₃)`. -/
theorem max_finrank_le_borderRank_of_isConcise {T : Tensor3 k V₁ V₂ V₃} (hT : IsConcise T) :
    max (Module.finrank k V₁) (max (Module.finrank k V₂) (Module.finrank k V₃)) ≤ borderRank T := by
  obtain ⟨h₁, h₂, h₃⟩ := isConcise_iff_finrank_range_flatten.1 hT
  have := finrank_range_flatten₁_le_borderRank T
  have := finrank_range_flatten₂_le_borderRank T
  have := finrank_range_flatten₃_le_borderRank T
  omega

theorem hasMinimalBorderRank_iff_borderRank_le {T : Tensor3 k V₁ V₂ V₃} :
    HasMinimalBorderRank T ↔ IsConcise T ∧
      borderRank T ≤ max (Module.finrank k V₁) (max (Module.finrank k V₂) (Module.finrank k V₃)) :=
  ⟨fun ⟨hC, hE⟩ ↦ ⟨hC, hE.le⟩,
    fun ⟨hC, hle⟩ ↦ ⟨hC, le_antisymm hle (max_finrank_le_borderRank_of_isConcise hC)⟩⟩

/-- Equivalent tensors of equal format simultaneously have or lack minimal border rank. -/
theorem IsEquivalent.hasMinimalBorderRank_iff
    [FiniteDimensional k W₁] [FiniteDimensional k W₂] [FiniteDimensional k W₃]
    (h₁ : Module.finrank k V₁ = Module.finrank k W₁)
    (h₂ : Module.finrank k V₂ = Module.finrank k W₂)
    (h₃ : Module.finrank k V₃ = Module.finrank k W₃)
    {T₁ : Tensor3 k V₁ V₂ V₃} {T₂ : Tensor3 k W₁ W₂ W₃} (hEq : IsEquivalent T₁ T₂) :
    HasMinimalBorderRank T₁ ↔ HasMinimalBorderRank T₂ := by
  obtain ⟨F₁, F₂, F₃, rfl⟩ := (isEquivalent_iff_exists_equivTensor3 h₁ h₂ h₃).1 hEq
  simp [HasMinimalBorderRank, isConcise_equivTensor3_iff, h₁, h₂, h₃]

/-- When `dim V₁ ≤ 1`, border rank coincides with tensor rank. -/
theorem borderRank_eq_tensorRank_of_finrank_left_le_one (h : Module.finrank k V₁ ≤ 1)
    (T : Tensor3 k V₁ V₂ V₃) : borderRank T = tensorRank T := by
  refine le_antisymm (borderRank_le_tensorRank T) ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · have : Subsingleton V₁ := Module.finrank_zero_iff.1 h0
    have hT0 : T = 0 := by
      induction T using Tensor3.induction_on with
      | pure v₁ v₂ v₃ => rw [Subsingleton.elim v₁ 0, pureTensor3_zero_left]
      | add x y hx hy => simp [hx, hy]
    simp [hT0]
  · let b₁ := Module.finBasisOfFinrankEq k V₁ h1
    let e₁ : V₁ := b₁ 0; let α₁ : Module.Dual k V₁ := b₁.coord 0
    have hv₁ (v : V₁) : v = α₁ v • e₁ := by simpa [e₁, α₁] using (b₁.sum_repr v).symm
    let M : V₂ ⊗[k] V₃ := flatten₁ T α₁
    have hTM : T = (TensorProduct.assoc k V₁ V₂ V₃).symm (e₁ ⊗ₜ[k] M) := by
      induction T using Tensor3.induction_on with
      | pure v₁ v₂ v₃ =>
        have hsmul : (α₁ v₁ • e₁) ⊗ₜ[k] (v₂ ⊗ₜ[k] v₃) = e₁ ⊗ₜ[k] (α₁ v₁ • (v₂ ⊗ₜ[k] v₃)) := by
          rw [TensorProduct.smul_tmul]
        change pureTensor3 v₁ v₂ v₃ = (TensorProduct.assoc k V₁ V₂ V₃).symm
          (e₁ ⊗ₜ[k] (α₁ v₁ • (v₂ ⊗ₜ[k] v₃)))
        rw [← hsmul, ← hv₁ v₁]; rfl
      | add x y hx hy =>
        dsimp only [M] at hx hy ⊢
        rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, map_add, ← hx, ← hy]
    obtain ⟨v₂, v₃, hM⟩ := exists_sum_tmul_tensor2Rank M
    have hTsum : T = ∑ s : Fin (tensor2Rank M), pureTensor3 e₁ (v₂ s) (v₃ s) := by
      rw [hTM]
      have hM' : e₁ ⊗ₜ[k] M = e₁ ⊗ₜ[k] (∑ s, v₂ s ⊗ₜ[k] v₃ s) := congrArg (e₁ ⊗ₜ[k] ·) hM
      rw [hM', TensorProduct.tmul_sum, map_sum]; rfl
    let g : V₁ ⊗[k] V₃ →ₗ[k] V₃ :=
      (TensorProduct.lid k V₃).toLinearMap ∘ₗ TensorProduct.map α₁ LinearMap.id
    have hα₁e₁ : α₁ e₁ = 1 := by simp [e₁, α₁]
    have hg : g ∘ₗ flatten₂ T = matToLin M := by
      ext β; rw [LinearMap.comp_apply, hTsum,
        show matToLin M β = matToLin (∑ s, v₂ s ⊗ₜ[k] v₃ s) β from congrArg (matToLin · β) hM]
      simp [g, map_sum, LinearMap.sum_apply, hα₁e₁]
    calc
      tensorRank T ≤ tensor2Rank M := tensorRank_le_iff.2 ⟨fun _ ↦ e₁, v₂, v₃, hTsum⟩
      _ = Module.finrank k (LinearMap.range (matToLin M)) := tensor2Rank_eq_finrank_range_matToLin M
      _ = Module.finrank k (LinearMap.range (g ∘ₗ flatten₂ T)) := by rw [hg]
      _ ≤ Module.finrank k (LinearMap.range (flatten₂ T)) := by
        rw [LinearMap.range_comp]; exact Submodule.finrank_map_le g _
      _ ≤ borderRank T := finrank_range_flatten₂_le_borderRank T

/-- When `dim V₂ ≤ 1`, border rank coincides with tensor rank. -/
theorem borderRank_eq_tensorRank_of_finrank_mid_le_one (h : Module.finrank k V₂ ≤ 1)
    (T : Tensor3 k V₁ V₂ V₃) : borderRank T = tensorRank T := by
  rw [← borderRank_swap₁₂Tensor3, ← tensorRank_swap₁₂Tensor3]
  exact borderRank_eq_tensorRank_of_finrank_left_le_one h (swap₁₂Tensor3 T)

/-- When `dim V₃ ≤ 1`, border rank coincides with tensor rank. -/
theorem borderRank_eq_tensorRank_of_finrank_right_le_one (h : Module.finrank k V₃ ≤ 1)
    (T : Tensor3 k V₁ V₂ V₃) : borderRank T = tensorRank T := by
  rw [← borderRank_swap₁₃Tensor3, ← tensorRank_swap₁₃Tensor3]
  exact borderRank_eq_tensorRank_of_finrank_left_le_one h (swap₁₃Tensor3 T)

end FiniteDimensional

end Field

end Papers.arxiv_1606_04253
