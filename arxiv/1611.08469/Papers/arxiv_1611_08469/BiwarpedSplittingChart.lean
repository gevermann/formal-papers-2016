module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.BiwarpedProduct
public import Papers.arxiv_1611_08469.KahlerSubmanifold
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import PaperLib.Geometry.Riemannian.IsometricEmbedding
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Frobenius Chart and Pullback Frame for Local Biwarped Product Splitting

Supporting definitions and Frobenius/Koszul chart lemmas for the Dillen–Nölker local
multiply-warped splitting theorem (`BiwarpedSplitting.lean`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- totally umbilical, normal-parallel, and spherical distributions on Riemannian manifolds;
- involutivity of `𝒟₁ ⊕ 𝒟₂` when `𝒟₁, 𝒟₂` are spherical and `𝒟₀ ⊕ 𝒟₂`, `𝒟₀ ⊕ 𝒟₁` are
  autoparallel;
- Frobenius local product ball chart adapted to `𝒟₀, 𝒟₁, 𝒟₂` and its commuting pullback frame;
- Koszul differentiation and slice-constancy lemmas along coordinate fibers.

## Main declarations

- `Papers.arxiv_1611_08469.IsTotallyUmbilicalDist`,
  `Papers.arxiv_1611_08469.IsParallelInNormalDist`,
  `Papers.arxiv_1611_08469.IsSphericalDist`:
  totally umbilical, normal-parallel, and spherical distributions on a Riemannian manifold.
- `Papers.arxiv_1611_08469.PullbackFrameData`: Frobenius chart pullback frame data.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 5, Remark 5.1; Dillen–Nölker 1993,
*J. Reine Angew. Math.* 435, Remark 2.1): `IsTotallyUmbilicalDist`, `IsParallelInNormalDist`,
`IsSphericalDist`, and the coordinate chart/frame construction used in
`dillenNolker_local_biwarped_splitting`.

-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

universe u

section SphericalDistributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A distribution `𝒟` on a Riemannian manifold `M` is **totally umbilical** with normal mean
curvature vector field `H_vec` if `H_vec(x) ∈ (𝒟_x)^⊥` everywhere and
`⟪∇_X Y, E⟫ = ⟪X, Y⟫ ⟪H_vec(x), E⟫` for all local differentiable sections `X, Y` of `𝒟` and
`E ∈ (𝒟_x)^⊥`. -/
@[expose] def IsTotallyUmbilicalDist (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) : Prop :=
  (∀ x, H_vec x ∈ (D x)ᗮ) ∧ ∀ ⦃U : Set M⦄, IsOpen U → ∀ (X Y : Π y : M, TangentSpace I y),
    (∀ y ∈ U, X y ∈ D y) → (∀ y ∈ U, Y y ∈ D y) → MDiff[U] (T% X) → MDiff[U] (T% Y) →
    ∀ x ∈ U, ∀ E ∈ (D x)ᗮ,
      inner ℝ (leviCivitaConnection I M Y x (X x)) E = inner ℝ (X x) (Y x) * inner ℝ (H_vec x) E

/-- Characterizing lemma for `IsTotallyUmbilicalDist`. -/
theorem isTotallyUmbilicalDist_iff (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) :
    IsTotallyUmbilicalDist I D H_vec ↔
      (∀ x, H_vec x ∈ (D x)ᗮ) ∧ ∀ ⦃U : Set M⦄, IsOpen U → ∀ (X Y : Π y : M, TangentSpace I y),
        (∀ y ∈ U, X y ∈ D y) → (∀ y ∈ U, Y y ∈ D y) → MDiff[U] (T% X) → MDiff[U] (T% Y) →
        ∀ x ∈ U, ∀ E ∈ (D x)ᗮ, inner ℝ (leviCivitaConnection I M Y x (X x)) E =
          inner ℝ (X x) (Y x) * inner ℝ (H_vec x) E := Iff.rfl

/-- A normal vector field `H_vec` to a distribution `𝒟` on `M` is **parallel in the normal bundle**
`(𝒟)^⊥` if `H_vec` is differentiable and `⟪∇_X H_vec, E⟫ = 0` for all `X ∈ 𝒟_x`, `E ∈ (𝒟_x)^⊥`. -/
@[expose] def IsParallelInNormalDist (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) : Prop :=
  MDiff (T% H_vec) ∧ ∀ (x : M) (X E : TangentSpace I x),
    X ∈ D x → E ∈ (D x)ᗮ → inner ℝ (leviCivitaConnection I M H_vec x X) E = 0

/-- Characterizing lemma for `IsParallelInNormalDist`. -/
theorem isParallelInNormalDist_iff (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) :
    IsParallelInNormalDist I D H_vec ↔ MDiff (T% H_vec) ∧ ∀ (x : M) (X E : TangentSpace I x),
      X ∈ D x → E ∈ (D x)ᗮ → inner ℝ (leviCivitaConnection I M H_vec x X) E = 0 := Iff.rfl

/-- A distribution `𝒟` on `M` is **spherical** if it is totally umbilical with normal mean
curvature vector field `H_vec` parallel in `(𝒟)^⊥`. -/
@[expose] def IsSphericalDist (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) : Prop :=
  IsTotallyUmbilicalDist I D H_vec ∧ IsParallelInNormalDist I D H_vec

/-- Characterizing lemma for `IsSphericalDist`. -/
theorem isSphericalDist_iff (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (H_vec : Π x : M, TangentSpace I x) :
    IsSphericalDist I D H_vec ↔
      IsTotallyUmbilicalDist I D H_vec ∧ IsParallelInNormalDist I D H_vec := Iff.rfl

end SphericalDistributions

section OrthogonalSubmodules

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma disjoint_of_orthogonal {A B : Submodule ℝ V}
    (horth : ∀ u v, u ∈ A → v ∈ B → inner ℝ u v = 0) : Disjoint A B :=
  Submodule.disjoint_def.mpr fun x hxA hxB ↦ inner_self_eq_zero.mp (horth x x hxA hxB)

private lemma decompose_three_sup {D₀ D₁ D₂ : Submodule ℝ V} (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) (v : V) :
    ∃ v₀ ∈ D₀, ∃ v₁ ∈ D₁, ∃ v₂ ∈ D₂, v = v₀ + v₁ + v₂ := by
  obtain ⟨w, hw, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : v ∈ _)
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, rfl⟩

private lemma mem_sup_iff_forall_inner_eq_zero {D₀ D₁ D₂ : Submodule ℝ V}
    (h01 : ∀ u v, u ∈ D₀ → v ∈ D₁ → inner ℝ u v = 0)
    (h02 : ∀ u v, u ∈ D₀ → v ∈ D₂ → inner ℝ u v = 0)
    (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) (v : V) : v ∈ D₁ ⊔ D₂ ↔ ∀ u₀ ∈ D₀, inner ℝ v u₀ = 0 := by
  refine ⟨fun hv u₀ hu₀ ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [inner_add_left, real_inner_comm u₀ v₁, h01 u₀ v₁ hu₀ hv₁,
      real_inner_comm u₀ v₂, h02 u₀ v₂ hu₀ hv₂, add_zero]
  · obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, rfl⟩ := decompose_three_sup htop v
    have h := hv v₀ hv₀
    rw [inner_add_left, inner_add_left, real_inner_comm v₀ v₁, h01 v₀ v₁ hv₀ hv₁,
      real_inner_comm v₀ v₂, h02 v₀ v₂ hv₀ hv₂] at h
    rw [inner_self_eq_zero.mp (by linarith : inner ℝ v₀ v₀ = 0), zero_add]
    exact Submodule.add_mem_sup hv₁ hv₂

private lemma inf_complements_eq_first {D₀ D₁ D₂ : Submodule ℝ V}
    (h01 : ∀ u v, u ∈ D₀ → v ∈ D₁ → inner ℝ u v = 0)
    (h02 : ∀ u v, u ∈ D₀ → v ∈ D₂ → inner ℝ u v = 0)
    (h12 : ∀ u v, u ∈ D₁ → v ∈ D₂ → inner ℝ u v = 0)
    (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) : (D₀ ⊔ D₂) ⊓ (D₀ ⊔ D₁) = D₀ := by
  ext v; simp only [Submodule.mem_inf]
  refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun hv ↦ ⟨Submodule.mem_sup_left hv, Submodule.mem_sup_left hv⟩⟩
  have horth1 := (mem_sup_iff_forall_inner_eq_zero
    (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h01 w u hw hu) h12
    (by rw [sup_comm D₁ D₀, htop]) v).mp hv1
  have horth2 := (mem_sup_iff_forall_inner_eq_zero
    (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h02 w u hw hu)
    (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h12 w u hw hu)
    (by rw [sup_assoc, sup_comm, htop]) v).mp hv2
  obtain ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, rfl⟩ := decompose_three_sup htop v
  have h1 := horth1 v₁ hv₁; have h2 := horth2 v₂ hv₂
  rw [inner_add_left, inner_add_left, h01 v₀ v₁ hv₀ hv₁, real_inner_comm v₁ v₂,
    h12 v₁ v₂ hv₁ hv₂] at h1
  rw [inner_add_left, inner_add_left, h02 v₀ v₂ hv₀ hv₂, h12 v₁ v₂ hv₁ hv₂] at h2
  rw [inner_self_eq_zero.mp (by linarith : inner ℝ v₁ v₁ = 0),
    inner_self_eq_zero.mp (by linarith : inner ℝ v₂ v₂ = 0), add_zero, add_zero]; exact hv₀

private lemma inf_three_complements_eq_bot {D₀ D₁ D₂ : Submodule ℝ V}
    (h01 : ∀ u v, u ∈ D₀ → v ∈ D₁ → inner ℝ u v = 0)
    (h02 : ∀ u v, u ∈ D₀ → v ∈ D₂ → inner ℝ u v = 0)
    (h12 : ∀ u v, u ∈ D₁ → v ∈ D₂ → inner ℝ u v = 0)
    (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) : (D₁ ⊔ D₂) ⊓ ((D₀ ⊔ D₂) ⊓ (D₀ ⊔ D₁)) = ⊥ := by
  rw [inf_complements_eq_first h01 h02 h12 htop, eq_bot_iff]; intro v ⟨hv12, hv0⟩
  exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp
    ((mem_sup_iff_forall_inner_eq_zero h01 h02 htop v).mp hv12 v hv0))

private lemma finrank_top_eq_sum_three [FiniteDimensional ℝ V] {D₀ D₁ D₂ : Submodule ℝ V}
    (h01 : ∀ u v, u ∈ D₀ → v ∈ D₁ → inner ℝ u v = 0)
    (h02 : ∀ u v, u ∈ D₀ → v ∈ D₂ → inner ℝ u v = 0)
    (h12 : ∀ u v, u ∈ D₁ → v ∈ D₂ → inner ℝ u v = 0) (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) :
    finrank ℝ (⊤ : Submodule ℝ V) = finrank ℝ D₀ + finrank ℝ D₁ + finrank ℝ D₂ := by
  have hd01 : Disjoint D₀ D₁ := disjoint_of_orthogonal h01
  have hd01_2 : Disjoint (D₀ ⊔ D₁) D₂ := disjoint_of_orthogonal fun u v hu hv ↦ by
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hu
    rw [inner_add_left, h02 u₀ v hu₀ hv, h12 u₁ v hu₁ hv, add_zero]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq D₀ D₁
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (D₀ ⊔ D₁) D₂
  rw [hd01.eq_bot, finrank_bot, add_zero] at h1
  rw [hd01_2.eq_bot, finrank_bot, add_zero, htop, h1] at h2; exact h2

end OrthogonalSubmodules

section StepADistributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma isContMDiffDistribution_sup_of_disjoint {n : ℕ∞ω} {k₁ k₂ : ℕ}
    {D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD₁ : IsContMDiffDistribution I n k₁ D₁) (hD₂ : IsContMDiffDistribution I n k₂ D₂)
    (hdisj : ∀ x, Disjoint (D₁ x) (D₂ x)) :
    IsContMDiffDistribution I n (k₁ + k₂) (fun x ↦ D₁ x ⊔ D₂ x) := by
  rw [TauCeti.isContMDiffDistribution_iff]; intro x
  obtain ⟨U₁, hU₁, hx₁, X₁, hX₁⟩ := TauCeti.isContMDiffDistribution_iff.mp hD₁ x
  obtain ⟨U₂, hU₂, hx₂, X₂, hX₂⟩ := TauCeti.isContMDiffDistribution_iff.mp hD₂ x
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, fun i ↦ Fin.addCases X₁ X₂ i,
    ⟨fun i ↦ Fin.addCases (fun j ↦ by simpa using (hX₁.contMDiffOn j).mono inter_subset_left)
      (fun j ↦ by simpa using (hX₂.contMDiffOn j).mono inter_subset_right) i,
     fun {y} hy ↦ ?_, fun {y} hy ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_add] at hc; simp only [Fin.addCases_left, Fin.addCases_right] at hc
    have hmem₁ : (∑ i : Fin k₁, c (Fin.castAdd k₂ i) • X₁ i y) ∈ D₁ y :=
      Submodule.sum_mem _ fun i _ ↦ (D₁ y).smul_mem _ (hX₁.isSubbundleFrameOn.apply_mem i hy.1)
    have hmem₂ : (∑ j : Fin k₂, c (Fin.natAdd k₁ j) • X₂ j y) ∈ D₂ y :=
      Submodule.sum_mem _ fun j _ ↦ (D₂ y).smul_mem _ (hX₂.isSubbundleFrameOn.apply_mem j hy.2)
    have h0₁ : ∑ i : Fin k₁, c (Fin.castAdd k₂ i) • X₁ i y = 0 :=
      Submodule.disjoint_def.mp (hdisj y) _ hmem₁
        (eq_neg_of_add_eq_zero_left hc ▸ (D₂ y).neg_mem hmem₂)
    rw [h0₁, zero_add] at hc
    exact Fin.addCases (Fintype.linearIndependent_iff.mp (hX₁.linearIndependent hy.1) _ h0₁)
      (Fintype.linearIndependent_iff.mp (hX₂.linearIndependent hy.2) _ hc)
  · have hrange : range (fun i : Fin (k₁ + k₂) ↦ Fin.addCases X₁ X₂ i y) =
        range (X₁ · y) ∪ range (X₂ · y) := by
      ext v; simp only [mem_range, mem_union]; refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact Fin.addCases (fun j ↦ Or.inl ⟨j, by simp⟩) (fun j ↦ Or.inr ⟨j, by simp⟩) i
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        exacts [⟨Fin.castAdd k₂ j, by simp⟩, ⟨Fin.natAdd k₁ j, by simp⟩]
    rw [hrange, Submodule.span_union, hX₁.span_eq hy.1, hX₂.span_eq hy.2]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma inner_leviCivita_eq_neg_of_eventually_orthogonal
    {W U_sec : Π y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) (hU : MDiffAt (T% U_sec) x)
    (horth : ∀ᶠ y in 𝓝 x, inner ℝ (W y) (U_sec y) = 0) (v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M W x v) (U_sec x) =
      -inner ℝ (W x) (leviCivitaConnection I M U_sec x v) := by
  let V_ext : Π y : M, TangentSpace I y := FiberBundle.extend E v
  have hV : MDiffAt (T% V_ext) x := FiberBundle.mdifferentiableAt_extend I E v
  have h1 := two_inner_leviCivitaConnection_eq_koszul hV hW hU
  have h2 := two_inner_leviCivitaConnection_eq_koszul hV hU hW
  have h3 := koszul_add_koszul_swap_last_two (I := I) (X := W) (Y := U_sec) (Z := V_ext) (x := x)
  have hev : (fun y ↦ inner ℝ (W y) (U_sec y)) =ᶠ[𝓝 x] fun _ ↦ 0 := horth
  rw [hev.mvfderiv_eq, mvfderiv_const, zero_apply, mul_zero] at h3
  rw [show V_ext x = v from FiberBundle.extend_apply_self E v] at h1 h2
  rw [real_inner_comm (leviCivitaConnection I M U_sec x v) (W x)]; linarith

/-- Involutivity of `𝒟₁ ⊕ 𝒟₂` when `𝒟₁` and `𝒟₂` are spherical and their complements `𝒟₀ ⊕ 𝒟₂`
and `𝒟₀ ⊕ 𝒟₁` are autoparallel. -/
theorem isInvolutiveDistribution_sup_spherical {k₀ k₁ k₂ : ℕ}
    {D₀ D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {H₁ H₂ : Π x : M, TangentSpace I x}
    (h01 : ∀ x u v, u ∈ D₀ x → v ∈ D₁ x → inner ℝ u v = 0)
    (h02 : ∀ x u v, u ∈ D₀ x → v ∈ D₂ x → inner ℝ u v = 0)
    (h12 : ∀ x u v, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0) (htop : ∀ x, D₀ x ⊔ D₁ x ⊔ D₂ x = ⊤)
    (hD₀ : IsContMDiffDistribution I ∞ k₀ D₀) (hD₁ : IsContMDiffDistribution I ∞ k₁ D₁)
    (hD₂ : IsContMDiffDistribution I ∞ k₂ D₂)
    (hSph₁ : IsSphericalDist I D₁ H₁) (hSph₂ : IsSphericalDist I D₂ H₂)
    (hAuto₁ : IsAutoparallel I (fun x ↦ D₀ x ⊔ D₂ x))
    (hAuto₂ : IsAutoparallel I (fun x ↦ D₀ x ⊔ D₁ x)) :
    IsInvolutiveDistribution I (fun x ↦ D₁ x ⊔ D₂ x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have htor := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I M)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
  rw [CovariantDerivative.isTorsionFree_iff] at htor
  rw [TauCeti.isInvolutiveDistribution_iff]; intro O hO V W hVd hWd hVmem hWmem x hx
  rw [mem_sup_iff_forall_inner_eq_zero (h01 x) (h02 x) (htop x)]; intro u₀ hu₀
  obtain ⟨O₀, hO₀, hx₀, U_sec, hU_c, hU_mem, hU_x⟩ :=
    hD₀.exists_contMDiffOn_apply_eq (x := x) ⟨u₀, hu₀⟩
  have hU_mdiff : MDiff[O₀] (T% U_sec) := hU_c.mdifferentiableOn (by simp)
  have hU_at : MDiffAt (T% U_sec) x := (hU_mdiff x hx₀).mdifferentiableAt (hO₀.mem_nhds hx₀)
  have hdiag : ∀ {k_i : ℕ} {D_i : Π z : M, Submodule ℝ (TangentSpace I z)}
      {H_i : Π z : M, TangentSpace I z}, IsContMDiffDistribution I ∞ k_i D_i →
      IsSphericalDist I D_i H_i → (∀ z u v, u ∈ D₀ z → v ∈ D_i z → inner ℝ u v = 0) →
      ∀ {v_i y_i : TangentSpace I x}, v_i ∈ D_i x → y_i ∈ D_i x →
      -inner ℝ y_i (leviCivitaConnection I M U_sec x v_i) =
        inner ℝ v_i y_i * inner ℝ (H_i x) u₀ := by
    intro k_i D_i H_i hDi hSphi h0i v_i y_i hvi hyi
    obtain ⟨O₁, hO₁, hx₁, V₁, hV₁_c, hV₁_mem, hV₁_x⟩ :=
      hDi.exists_contMDiffOn_apply_eq (x := x) ⟨v_i, hvi⟩
    obtain ⟨O₁', hO₁', hx₁', Y₁, hY₁_c, hY₁_mem, hY₁_x⟩ :=
      hDi.exists_contMDiffOn_apply_eq (x := x) ⟨y_i, hyi⟩
    have hY₁_at : MDiffAt (T% Y₁) x :=
      ((hY₁_c.mdifferentiableOn (by simp)) x hx₁').mdifferentiableAt (hO₁'.mem_nhds hx₁')
    have horth₁ : ∀ᶠ y in 𝓝 x, inner ℝ (Y₁ y) (U_sec y) = 0 := by
      filter_upwards [hO₁'.mem_nhds hx₁', hO₀.mem_nhds hx₀] with y hy₁' hy₀'
      rw [real_inner_comm (U_sec y) (Y₁ y)]; exact h0i y _ _ (hU_mem y hy₀') (hY₁_mem y hy₁')
    have hsw := inner_leviCivita_eq_neg_of_eventually_orthogonal hY₁_at hU_at horth₁ v_i
    rw [hY₁_x, hU_x] at hsw
    have humb := hSphi.1.2 (hO₁.inter hO₁') V₁ Y₁ (fun y hy ↦ hV₁_mem y hy.1)
      (fun y hy ↦ hY₁_mem y hy.2) ((hV₁_c.mdifferentiableOn (by simp)).mono inter_subset_left)
      ((hY₁_c.mdifferentiableOn (by simp)).mono inter_subset_right) x ⟨hx₁, hx₁'⟩ u₀
      (((D_i x).mem_orthogonal' u₀).mpr fun w hw ↦ h0i x u₀ w hu₀ hw)
    rw [hV₁_x, hY₁_x] at humb; linarith
  have eval_inner : ∀ (Y : Π y : M, TangentSpace I y), MDiff[O] (T% Y) →
      (∀ y ∈ O, Y y ∈ D₁ y ⊔ D₂ y) → ∀ {v₁ v₂ y₁ y₂ : TangentSpace I x},
      v₁ ∈ D₁ x → v₂ ∈ D₂ x → y₁ ∈ D₁ x → y₂ ∈ D₂ x → Y x = y₁ + y₂ →
      inner ℝ (leviCivitaConnection I M Y x (v₁ + v₂)) u₀ =
        inner ℝ v₁ y₁ * inner ℝ (H₁ x) u₀ + inner ℝ v₂ y₂ * inner ℝ (H₂ x) u₀ := by
    intro Y hYd hYmem v₁ v₂ y₁ y₂ hv₁ hv₂ hy₁ hy₂ hYx
    have horth_YU : ∀ᶠ y in 𝓝 x, inner ℝ (Y y) (U_sec y) = 0 := by
      filter_upwards [hO.mem_nhds hx, hO₀.mem_nhds hx₀] with y hyO hyO₀
      exact (mem_sup_iff_forall_inner_eq_zero (h01 y) (h02 y) (htop y) (Y y)).mp
        (hYmem y hyO) (U_sec y) (hU_mem y hyO₀)
    have hstep1 := inner_leviCivita_eq_neg_of_eventually_orthogonal
      ((hYd x hx).mdifferentiableAt (hO.mem_nhds hx)) hU_at horth_YU (v₁ + v₂)
    rw [hU_x] at hstep1; rw [hstep1, hYx, map_add (leviCivitaConnection I M U_sec x) v₁ v₂,
      inner_add_left, inner_add_right, inner_add_right]
    have hcross₁₂ : inner ℝ y₁ (leviCivitaConnection I M U_sec x v₂) = 0 := by
      obtain ⟨a₀, ha₀, a₂, ha₂, ha_eq⟩ := Submodule.mem_sup.mp
        (hAuto₁ hO₀ U_sec (fun y hy ↦ Submodule.mem_sup_left (hU_mem y hy))
          x hx₀ hU_mdiff v₂ (Submodule.mem_sup_right hv₂))
      rw [← ha_eq, inner_add_right, real_inner_comm a₀ y₁, h01 x a₀ y₁ ha₀ hy₁,
        h12 x y₁ a₂ hy₁ ha₂, add_zero]
    have hcross₂₁ : inner ℝ y₂ (leviCivitaConnection I M U_sec x v₁) = 0 := by
      obtain ⟨a₀, ha₀, a₁, ha₁, ha_eq⟩ := Submodule.mem_sup.mp
        (hAuto₂ hO₀ U_sec (fun y hy ↦ Submodule.mem_sup_left (hU_mem y hy))
          x hx₀ hU_mdiff v₁ (Submodule.mem_sup_right hv₁))
      rw [← ha_eq, inner_add_right, real_inner_comm a₀ y₂, h02 x a₀ y₂ ha₀ hy₂,
        real_inner_comm a₁ y₂, h12 x a₁ y₂ ha₁ hy₂, add_zero]
    have hd1 := hdiag hD₁ hSph₁ h01 hv₁ hy₁; have hd2 := hdiag hD₂ hSph₂ h02 hv₂ hy₂; linarith
  obtain ⟨v₁, hv₁, v₂, hv₂, hVx_eq⟩ := Submodule.mem_sup.mp (hVmem x hx)
  obtain ⟨w₁, hw₁, w₂, hw₂, hWx_eq⟩ := Submodule.mem_sup.mp (hWmem x hx)
  have hVW := eval_inner W hWd hWmem hv₁ hv₂ hw₁ hw₂ hWx_eq.symm
  have hWV := eval_inner V hVd hVmem hw₁ hw₂ hv₁ hv₂ hVx_eq.symm
  rw [hVx_eq] at hVW; rw [hWx_eq] at hWV
  rw [← htor ((hVd x hx).mdifferentiableAt (hO.mem_nhds hx))
      ((hWd x hx).mdifferentiableAt (hO.mem_nhds hx)),
    inner_sub_left, hVW, hWV, real_inner_comm v₁ w₁, real_inner_comm v₂ w₂]; ring

end StepADistributions

section FrobeniusChartAndPullbackFrame

private lemma hasMFDerivAt_prodMk_space
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M M'] {f : M' → E₁} {g : M' → E₂} {x : M'}
    {df : TangentSpace I_M x →L[ℝ] E₁} {dg : TangentSpace I_M x →L[ℝ] E₂}
    (hf : HasMFDerivAt I_M 𝓘(ℝ, E₁) f x df) (hg : HasMFDerivAt I_M 𝓘(ℝ, E₂) g x dg) :
    HasMFDerivAt I_M 𝓘(ℝ, E₁ × E₂) (fun y ↦ (f y, g y)) x (df.prod dg) :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

/-- Product rule for the directional derivative `mvfderiv` of the Riemannian inner product of two
vector fields along a tangent vector `Z q`. -/
theorem metricProductRule_mvfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {X Y Z : Π x : M, TangentSpace I x} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    mvfderiv I (fun r ↦ inner ℝ (X r) (Y r)) q (Z q) =
      inner ℝ (leviCivitaConnection I M X q (Z q)) (Y q) +
        inner ℝ (leviCivitaConnection I M Y q (Z q)) (X q) := by
  have h1 := two_inner_leviCivitaConnection_eq_koszul hZ hX hY
  have h2 := two_inner_leviCivitaConnection_eq_koszul hZ hY hX
  have h3 := koszul_add_koszul_swap_last_two (I := I) (X := X) (Y := Y) (Z := Z) (x := q)
  linarith

/-- Existence of a local Frobenius product ball chart `Θ : M → T₀ × (T₁ × T₂)` adapted to three
orthogonal smooth distributions `D₀, D₁, D₂` whose pairwise sums are involutive. -/
theorem exists_frobenius_ball_chart
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [I.Boundaryless] {k₀ k₁ k₂ : ℕ}
    {D₀ D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)}
    (h01 : ∀ x u v, u ∈ D₀ x → v ∈ D₁ x → inner ℝ u v = 0)
    (h02 : ∀ x u v, u ∈ D₀ x → v ∈ D₂ x → inner ℝ u v = 0)
    (h12 : ∀ x u v, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0) (htop : ∀ x, D₀ x ⊔ D₁ x ⊔ D₂ x = ⊤)
    (hD₀ : IsContMDiffDistribution I ∞ k₀ D₀) (hD₁ : IsContMDiffDistribution I ∞ k₁ D₁)
    (hD₂ : IsContMDiffDistribution I ∞ k₂ D₂)
    (hK₀_inv : IsInvolutiveDistribution I (fun x ↦ D₁ x ⊔ D₂ x))
    (hK₁_inv : IsInvolutiveDistribution I (fun x ↦ D₀ x ⊔ D₂ x))
    (hK₂_inv : IsInvolutiveDistribution I (fun x ↦ D₀ x ⊔ D₁ x)) (p₀ : M) :
    ∃ (T₀ T₁ T₂ : Submodule ℝ E) (r : ℝ) (_ : 0 < r)
      (Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞),
      p₀ ∈ Θ.source ∧
      Θ.target = Metric.ball (0 : T₀) r ×ˢ (Metric.ball (0 : T₁) r ×ˢ Metric.ball (0 : T₂) r) ∧
      (∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
        v ∈ D₀ z ↔ (mvfderiv I Θ z v).2.1 = 0 ∧ (mvfderiv I Θ z v).2.2 = 0) ∧
      (∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
        v ∈ D₁ z ↔ (mvfderiv I Θ z v).1 = 0 ∧ (mvfderiv I Θ z v).2.2 = 0) ∧
      (∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
        v ∈ D₂ z ↔ (mvfderiv I Θ z v).1 = 0 ∧ (mvfderiv I Θ z v).2.1 = 0) := by
  let K₀ : Π x : M, Submodule ℝ (TangentSpace I x) := fun x ↦ D₁ x ⊔ D₂ x
  let K₁ : Π x : M, Submodule ℝ (TangentSpace I x) := fun x ↦ D₀ x ⊔ D₂ x
  let K₂ : Π x : M, Submodule ℝ (TangentSpace I x) := fun x ↦ D₀ x ⊔ D₁ x
  have hp₀_int : I.IsInteriorPoint p₀ := BoundarylessManifold.isInteriorPoint
  have hdimE : finrank ℝ E = k₀ + k₁ + k₂ := by
    change finrank ℝ (TangentSpace I p₀) = k₀ + k₁ + k₂
    have hsum := finrank_top_eq_sum_three (h01 p₀) (h02 p₀) (h12 p₀) (htop p₀)
    rw [finrank_top, hD₀.finrank_eq p₀, hD₁.finrank_eq p₀, hD₂.finrank_eq p₀] at hsum; exact hsum
  have hex_proj : ∀ {m_i : ℕ} (k_i : ℕ) {K_i : Π x : M, Submodule ℝ (TangentSpace I x)},
      IsInvolutiveDistribution I K_i → IsContMDiffDistribution I ∞ m_i K_i →
      finrank ℝ E = m_i + k_i → ∃ (T_i : Submodule ℝ E) (Φ_i : PartialEquiv M E)
        (π_i : E →L[ℝ] T_i), IsOpen Φ_i.source ∧ p₀ ∈ Φ_i.source ∧ finrank ℝ T_i = k_i ∧
        ContMDiffOn I 𝓘(ℝ, E) ∞ Φ_i Φ_i.source ∧
        ∀ z ∈ Φ_i.source, ∀ v : TangentSpace I z, π_i (mvfderiv I Φ_i z v) = 0 ↔ v ∈ K_i z := by
    intro m_i k_i K_i hinv hreg hdim_i
    obtain ⟨Φ_i, W_i, hopen, hp, hdimW, hsm, hmap, hinj⟩ := hinv.exists_flatChart_extend
      (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)) ((by simp) : ((⊤ : ℕ∞) : ℕ∞ω) + 1 ≤ ∞) hreg hp₀_int
    obtain ⟨T_i, hT_i⟩ := W_i.exists_isCompl
    let π_i : E →L[ℝ] T_i := (T_i.projectionOnto W_i hT_i.symm).toContinuousLinearMap
    have hker : LinearMap.ker π_i.toLinearMap = W_i := Submodule.ker_projectionOnto hT_i.symm
    have hdimT : finrank ℝ T_i = k_i := by have := Submodule.finrank_add_eq_of_isCompl hT_i; omega
    refine ⟨T_i, Φ_i, π_i, hopen, hp, hdimT, hsm, fun z hz v ↦ ?_⟩
    have hmv : (K_i z).map (mvfderiv I Φ_i z).toLinearMap = W_i := hmap z hz
    change π_i.toLinearMap (mvfderiv I Φ_i z v) = 0 ↔ v ∈ K_i z
    rw [← LinearMap.mem_ker, hker, ← hmv, Submodule.mem_map]
    exact ⟨by rintro ⟨u, hu, huv⟩; rwa [← hinj z hz huv], fun hv ↦ ⟨v, hv, rfl⟩⟩
  obtain ⟨T₀, Φ₀, π₀, hΦ₀_open, hp₀₀, hdimT₀, hΦ₀_sm, hmem₀⟩ := hex_proj k₀ hK₀_inv
    (isContMDiffDistribution_sup_of_disjoint hD₁ hD₂ fun x ↦ disjoint_of_orthogonal (h12 x))
    (by omega)
  obtain ⟨T₁, Φ₁, π₁, hΦ₁_open, hp₀₁, hdimT₁, hΦ₁_sm, hmem₁⟩ := hex_proj k₁ hK₁_inv
    (isContMDiffDistribution_sup_of_disjoint hD₀ hD₂ fun x ↦ disjoint_of_orthogonal (h02 x))
    (by omega)
  obtain ⟨T₂, Φ₂, π₂, hΦ₂_open, hp₀₂, hdimT₂, hΦ₂_sm, hmem₂⟩ := hex_proj k₂ hK₂_inv
    (isContMDiffDistribution_sup_of_disjoint hD₀ hD₁ fun x ↦ disjoint_of_orthogonal (h01 x))
    (by omega)
  let E_prod := ↥T₀ × (↥T₁ × ↥T₂)
  have hdim_prod : finrank ℝ E = finrank ℝ E_prod := by
    change finrank ℝ E = finrank ℝ (↥T₀ × (↥T₁ × ↥T₂))
    rw [Module.finrank_prod, Module.finrank_prod, hdimT₀, hdimT₁, hdimT₂, hdimE]; omega
  let S : Set M := Φ₀.source ∩ (Φ₁.source ∩ Φ₂.source)
  have hS_open : IsOpen S := hΦ₀_open.inter (hΦ₁_open.inter hΦ₂_open)
  have hp₀S : p₀ ∈ S := ⟨hp₀₀, hp₀₁, hp₀₂⟩
  let F : M → E_prod := fun z ↦ (π₀ (Φ₀ z - Φ₀ p₀), (π₁ (Φ₁ z - Φ₁ p₀), π₂ (Φ₂ z - Φ₂ p₀)))
  have hF_sm : ContMDiffOn I 𝓘(ℝ, E_prod) ∞ F S :=
    ((π₀.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      (hΦ₀_sm.mono inter_subset_left)).prodMk_space
      (((π₁.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
        (hΦ₁_sm.mono (inter_subset_right.trans inter_subset_left))).prodMk_space
      ((π₂.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
        (hΦ₂_sm.mono (inter_subset_right.trans inter_subset_right))))
  have hproj_hd : ∀ {T_i : Type u} [NormedAddCommGroup T_i] [NormedSpace ℝ T_i]
      (π_i : E →L[ℝ] T_i) (Φ_i : PartialEquiv M E) (hΦ_o : IsOpen Φ_i.source)
      (hΦ_s : ContMDiffOn I 𝓘(ℝ, E) ∞ Φ_i Φ_i.source) {z : M} (hz : z ∈ Φ_i.source),
      HasMFDerivAt I 𝓘(ℝ, T_i) (fun y ↦ π_i (Φ_i y - Φ_i p₀)) z (π_i.comp (mvfderiv I Φ_i z)) := by
    intro T_i _ _ π_i Φ_i hΦ_o hΦ_s z hz
    exact (π_i.hasFDerivAt.comp (Φ_i z) ((hasFDerivAt_id (Φ_i z)).sub_const (Φ_i p₀))).hasMFDerivAt
      |>.comp z
      (((hΦ_s z hz).contMDiffAt (hΦ_o.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hF_deriv : ∀ z ∈ S, ∀ v : TangentSpace I z, mvfderiv I F z v =
      (π₀ (mvfderiv I Φ₀ z v), (π₁ (mvfderiv I Φ₁ z v), π₂ (mvfderiv I Φ₂ z v))) := by
    intro z hz v
    have hd := hasMFDerivAt_prodMk_space (hproj_hd π₀ Φ₀ hΦ₀_open hΦ₀_sm hz.1)
      (hasMFDerivAt_prodMk_space (hproj_hd π₁ Φ₁ hΦ₁_open hΦ₁_sm hz.2.1)
        (hproj_hd π₂ Φ₂ hΦ₂_open hΦ₂_sm hz.2.2))
    rw [mvfderiv_apply_eq_mfderiv_apply, hd.mfderiv]; rfl
  have hF_inj : ∀ z ∈ S, Function.Injective (mfderiv I 𝓘(ℝ, E_prod) F z) := by
    intro z hz u w huw
    rw [← sub_eq_zero] at huw ⊢; rw [← map_sub] at huw
    have huw' : mvfderiv I F z (u - w) = 0 := huw
    rw [hF_deriv z hz (u - w)] at huw'
    have hbot : u - w ∈ K₀ z ⊓ (K₁ z ⊓ K₂ z) :=
      ⟨(hmem₀ z hz.1 _).mp (congrArg Prod.fst huw'),
       (hmem₁ z hz.2.1 _).mp (congrArg (Prod.fst ∘ Prod.snd) huw'),
       (hmem₂ z hz.2.2 _).mp (congrArg (Prod.snd ∘ Prod.snd) huw')⟩
    rw [inf_three_complements_eq_bot (h01 z) (h02 z) (h12 z) (htop z)] at hbot
    exact (Submodule.mem_bot ℝ).mp hbot
  have hf_loc := isLocalDiffeomorphAt_of_injective_mfderiv hF_sm hS_open hp₀S
    hp₀_int (by norm_num) (hF_inj p₀ hp₀S) hdim_prod
  let Θ₀ : PartialDiffeomorph I 𝓘(ℝ, E_prod) M E_prod ∞ := hf_loc.localInverse.symm
  have hp₀Θ₀ : p₀ ∈ Θ₀.source := hf_loc.localInverse_mem_target
  have hEqΘ₀ : EqOn F Θ₀ Θ₀.source := fun z hz ↦ by
    have h1 := hf_loc.localInverse_right_inv (hf_loc.localInverse.map_target hz)
    rwa [hf_loc.localInverse.right_inv hz] at h1
  let Θ₁ := Θ₀.restrOpen S hS_open
  have hp₀Θ₁ : p₀ ∈ Θ₁.source := by rw [PartialDiffeomorph.restrOpen_source]; exact ⟨hp₀Θ₀, hp₀S⟩
  have hΘ₁_p₀ : Θ₁ p₀ = 0 := by rw [Θ₀.coe_restrOpen hS_open, ← hEqΘ₀ hp₀Θ₀]; simp [F]; rfl
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp Θ₁.open_target 0 (hΘ₁_p₀ ▸ Θ₁.map_source hp₀Θ₁)
  let B : Set E_prod := Metric.ball (0 : T₀) r ×ˢ (Metric.ball (0 : T₁) r ×ˢ Metric.ball (0 : T₂) r)
  have hB_eq : B = Metric.ball (0 : E_prod) r := by
    change Metric.ball (0 : T₀) r ×ˢ (Metric.ball (0 : T₁) r ×ˢ Metric.ball (0 : T₂) r) =
      Metric.ball ((0 : T₀), ((0 : T₁), (0 : T₂))) r
    rw [ball_prod_same, ball_prod_same]
  have hB_open : IsOpen B := hB_eq ▸ Metric.isOpen_ball
  let Θ : PartialDiffeomorph I 𝓘(ℝ, E_prod) M E_prod ∞ := (Θ₁.symm.restrOpen B hB_open).symm
  have hΘ_source_eq : Θ.source = Θ₁.source ∩ Θ₁ ⁻¹' B := by
    change (Θ₁.symm.restrOpen B hB_open).target = _; rw [PartialDiffeomorph.restrOpen_target]; rfl
  have hΘ_target : Θ.target = B := by
    change (Θ₁.symm.restrOpen B hB_open).source = B; rw [PartialDiffeomorph.restrOpen_source]
    exact inter_eq_self_of_subset_right (hB_eq ▸ hr_sub)
  have hΘ_sub_S : Θ.source ⊆ S := fun z hz ↦ by
    rw [hΘ_source_eq, PartialDiffeomorph.restrOpen_source] at hz; exact hz.1.2
  have hEqΘ : EqOn F Θ Θ.source := fun z hz ↦ by
    have hz' := hz; rw [hΘ_source_eq, PartialDiffeomorph.restrOpen_source] at hz'
    change F z = (Θ₁.symm.restrOpen B hB_open).toPartialEquiv.symm z
    rw [Θ₁.symm.coe_restrOpen_symm hB_open]; change F z = Θ₁ z; rw [Θ₀.coe_restrOpen hS_open]
    exact hEqΘ₀ hz'.1.1
  have hΘ_mvfderiv : ∀ z ∈ Θ.source, mvfderiv I Θ z = mvfderiv I F z :=
    fun z hz ↦ (hEqΘ.eventuallyEq_of_mem (Θ.open_source.mem_nhds hz)).symm.mvfderiv_eq
  have hp₀Θ : p₀ ∈ Θ.source := by
    rw [hΘ_source_eq]
    exact ⟨hp₀Θ₁, by change Θ₁ p₀ ∈ B; rw [hΘ₁_p₀, hB_eq]; exact Metric.mem_ball_self hr⟩
  refine ⟨T₀, T₁, T₂, r, hr, Θ, hp₀Θ, hΘ_target,
    fun z hz v ↦ ?_, fun z hz v ↦ ?_, fun z hz v ↦ ?_⟩
  · have hzS := hΘ_sub_S hz
    rw [hΘ_mvfderiv z hz, hF_deriv z hzS v,
      ← inf_complements_eq_first (h01 z) (h02 z) (h12 z) (htop z), Submodule.mem_inf,
      ← hmem₁ z hzS.2.1, ← hmem₂ z hzS.2.2]
  · have hzS := hΘ_sub_S hz
    have hD₁_eq : K₀ z ⊓ K₂ z = D₁ z := by
      have h := inf_complements_eq_first (D₀ := D₁ z) (D₁ := D₀ z) (D₂ := D₂ z)
        (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h01 z w u hw hu)
        (h12 z) (h02 z) (by rw [sup_comm (D₁ z) (D₀ z)]; exact htop z)
      rwa [sup_comm (D₁ z) (D₀ z)] at h
    rw [hΘ_mvfderiv z hz, hF_deriv z hzS v, ← hD₁_eq, Submodule.mem_inf,
      ← hmem₀ z hzS.1, ← hmem₂ z hzS.2.2]
  · have hzS := hΘ_sub_S hz
    have hD₂_eq : K₀ z ⊓ K₁ z = D₂ z := by
      have h := inf_complements_eq_first (D₀ := D₂ z) (D₁ := D₁ z) (D₂ := D₀ z)
        (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h12 z w u hw hu)
        (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h02 z w u hw hu)
        (fun u w hu hw ↦ by rw [real_inner_comm w u]; exact h01 z w u hw hu)
        (by rw [sup_comm (D₂ z) (D₁ z), sup_comm _ (D₀ z), ← sup_assoc]; exact htop z)
      rwa [sup_comm (D₂ z) (D₁ z), sup_comm (D₂ z) (D₀ z), inf_comm] at h
    rw [hΘ_mvfderiv z hz, hF_deriv z hzS v, ← hD₂_eq, Submodule.mem_inf,
      ← hmem₀ z hzS.1, ← hmem₁ z hzS.2.1]

/-- Decomposition of the manifold derivative of a map into a triple product manifold via
`tripleTangentEquiv`. -/
theorem hasMFDerivAt_triple_prod_eq
    {E_M E₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M M']
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {q : M'} {f₀ : M' → M₀} {f₁ : M' → M₁} {f₂ : M' → M₂}
    {df₀ : TangentSpace I_M q →L[ℝ] TangentSpace I₀ (f₀ q)}
    {df₁ : TangentSpace I_M q →L[ℝ] TangentSpace I₁ (f₁ q)}
    {df₂ : TangentSpace I_M q →L[ℝ] TangentSpace I₂ (f₂ q)}
    (hf₀ : HasMFDerivAt I_M I₀ f₀ q df₀) (hf₁ : HasMFDerivAt I_M I₁ f₁ q df₁)
    (hf₂ : HasMFDerivAt I_M I₂ f₂ q df₂) (v : TangentSpace I_M q) :
    tripleTangentEquiv (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (f₀ q, (f₁ q, f₂ q))
        (mfderiv I_M (I₀.prod (I₁.prod I₂)) (fun y ↦ (f₀ y, (f₁ y, f₂ y))) q v) =
      (df₀ v, (df₁ v, df₂ v)) := by
  have hd : HasMFDerivAt I_M (I₀.prod (I₁.prod I₂)) (fun y ↦ (f₀ y, (f₁ y, f₂ y))) q _ :=
    hf₀.prodMk (hf₁.prodMk hf₂)
  rw [hd.mfderiv, tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply,
    tangentSpaceProdEquiv_apply]
  exact Prod.ext rfl (Prod.ext rfl rfl)

/-- Koszul vanishing of `⟪∇_A B, C⟫` for three commuting vector fields with orthogonal `B, C` and
`A, B`, when `B ⟪C, A⟫ = 0`. -/
theorem inner_leviCivita_eq_zero_of_bracket_zero
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P] [IsManifold I_P 2 P]
    [RiemannianBundle (fun q : P ↦ TangentSpace I_P q)]
    [IsContMDiffRiemannianBundle I_P 1 E_P (fun q : P ↦ TangentSpace I_P q)]
    {A B C : Π q : P, TangentSpace I_P q} {q : P}
    (hA : MDiffAt (T% A) q) (hB : MDiffAt (T% B) q) (hC : MDiffAt (T% C) q)
    (hBC : ∀ r, inner ℝ (B r) (C r) = 0) (hAB : ∀ r, inner ℝ (A r) (B r) = 0)
    (hCA_deriv : mvfderiv I_P (fun r ↦ inner ℝ (C r) (A r)) q (B q) = 0)
    (hbrAB : mlieBracket I_P A B q = 0) (hbrAC : mlieBracket I_P A C q = 0)
    (hbrBC : mlieBracket I_P B C q = 0) :
    inner ℝ (leviCivitaConnection I_P P B q (A q)) (C q) = 0 := by
  have hkz := two_inner_leviCivitaConnection_eq_koszul hA hB hC
  have hBC' : mvfderiv I_P (fun y ↦ inner ℝ (B y) (C y)) q = 0 := by
    rw [(funext hBC : (fun y ↦ inner ℝ (B y) (C y)) = fun _ ↦ 0), mvfderiv_const]
  have hAB' : mvfderiv I_P (fun y ↦ inner ℝ (A y) (B y)) q = 0 := by
    rw [(funext hAB : (fun y ↦ inner ℝ (A y) (B y)) = fun _ ↦ 0), mvfderiv_const]
  rw [koszul_apply, hBC', hAB', zero_apply, zero_apply, hCA_deriv,
    hbrAB, hbrAC, hbrBC, inner_zero_left, inner_zero_left, inner_zero_left] at hkz
  linarith

/-- Koszul differentiation formula for `C ⟪A, B⟫` along a commuting frame pulled back along a
local Riemannian isometry when `B, C` and `C, A` are orthogonal. -/
theorem koszul_pullback_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P] [IsManifold I_P 2 P]
    [RiemannianBundle (fun q : P ↦ TangentSpace I_P q)]
    [IsContMDiffRiemannianBundle I_P 1 E_P (fun q : P ↦ TangentSpace I_P q)]
    {ψ_raw : P → M} (hiso : IsLocalRiemannianIsometry I_P I ψ_raw) {S : Set M} (hS : IsOpen S)
    (hψ_mem : ∀ q, ψ_raw q ∈ S)
    {vecP : E_P → Π q : P, TangentSpace I_P q} {vecM : E_P → Π x : M, TangentSpace I x}
    (hvecP_mdiff : ∀ c, MDifferentiable I_P I_P.tangent (T% (vecP c)))
    (hvecM_mdiffOn : ∀ c, MDiff[S] (T% (vecM c)))
    (hvecP_bracket : ∀ c c' q, mlieBracket I_P (vecP c) (vecP c') q = 0)
    (hmfderiv_vecP : ∀ c q, mfderiv I_P I ψ_raw q (vecP c q) = vecM c (ψ_raw q))
    (hmpullback_vecM : ∀ c, mpullback I_P I ψ_raw (vecM c) = vecP c)
    (A B C : E_P) (q : P)
    (hBC : ∀ r : P, inner ℝ (vecP B r) (vecP C r) = 0)
    (hCA : ∀ r : P, inner ℝ (vecP C r) (vecP A r) = 0) :
    mvfderiv I_P (fun r ↦ inner ℝ (vecP A r) (vecP B r)) q (vecP C q) =
      -2 * inner ℝ (leviCivitaConnection I M (vecM B) (ψ_raw q) (vecM A (ψ_raw q)))
        (vecM C (ψ_raw q)) := by
  have hlc := two_inner_leviCivitaConnection_eq_koszul (hvecP_mdiff A q)
    (hvecP_mdiff B q) (hvecP_mdiff C q)
  have hBC' : mvfderiv I_P (fun y ↦ inner ℝ (vecP B y) (vecP C y)) q = 0 := by
    rw [(funext hBC : (fun y ↦ inner ℝ (vecP B y) (vecP C y)) = fun _ ↦ 0), mvfderiv_const]
  have hCA' : mvfderiv I_P (fun y ↦ inner ℝ (vecP C y) (vecP A y)) q = 0 := by
    rw [(funext hCA : (fun y ↦ inner ℝ (vecP C y) (vecP A y)) = fun _ ↦ 0), mvfderiv_const]
  rw [koszul_apply, hBC', hCA', zero_apply, zero_apply,
    hvecP_bracket A B q, hvecP_bracket A C q, hvecP_bracket B C q,
    inner_zero_left, inner_zero_left, inner_zero_left] at hlc
  have hB_at : MDiffAt (T% (vecM B)) (ψ_raw q) :=
    ((hvecM_mdiffOn B) (ψ_raw q) (hψ_mem q)).mdifferentiableAt (hS.mem_nhds (hψ_mem q))
  have htr : inner ℝ (leviCivitaConnection I_P P (vecP B) q (vecP A q)) (vecP C q) =
      inner ℝ (leviCivitaConnection I M (vecM B) (ψ_raw q) (vecM A (ψ_raw q)))
        (vecM C (ψ_raw q)) := by
    have hpb := hiso.mfderiv_leviCivitaConnection_mpullback hB_at (vecP A q)
    rw [hmpullback_vecM B, hmfderiv_vecP A q] at hpb
    rw [← hiso.inner_mfderiv q, hpb, hmfderiv_vecP C q]
  linarith

private lemma const_along_slice
    {E_P E_i : Type u} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
    [NormedAddCommGroup E_i] [NormedSpace ℝ E_i]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H_P P]
    {N_i : Type u} [TopologicalSpace N_i] [ChartedSpace E_i N_i] [IsManifold 𝓘(ℝ, E_i) 1 N_i]
    [PreconnectedSpace N_i]
    {g : P → ℝ} (hg : MDifferentiable I_P 𝓘(ℝ, ℝ) g) (s : N_i → P)
    (hs_sm : ContMDiff 𝓘(ℝ, E_i) I_P ∞ s) {vecP : E_P → Π q : P, TangentSpace I_P q}
    (emb_i : E_i → E_P)
    (hvec : ∀ (x_i : N_i) (v_i : TangentSpace 𝓘(ℝ, E_i) x_i),
      ∃ c_i : E_i, mfderiv 𝓘(ℝ, E_i) I_P s x_i v_i = vecP (emb_i c_i) (s x_i))
    (h0 : ∀ (q : P) (c_i : E_i), mvfderiv I_P g q (vecP (emb_i c_i) q) = 0)
    (a b : N_i) : g (s a) = g (s b) := by
  refine (hg.comp (hs_sm.mdifferentiable (by simp))).apply_eq_of_mfderiv_eq_zero (fun x_i ↦ ?_) a b
  ext v_i; obtain ⟨c_i, hc_i⟩ := hvec x_i v_i
  change mfderiv 𝓘(ℝ, E_i) 𝓘(ℝ, ℝ) (g ∘ s) x_i v_i = 0
  rw [((hg (s x_i)).hasMFDerivAt.comp x_i
    (hs_sm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv, ContinuousLinearMap.comp_apply,
    hc_i]
  exact h0 (s x_i) c_i

/-- Data of a Frobenius coordinate ball chart `Θ : M → T₀ × (T₁ × T₂)` together with its
inverse parametrization `ψ_raw` on `M₀ × (M₁ × M₂)` and commuting coordinate vector fields. -/
structure PullbackFrameData
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (D₀ : Π x : M, Submodule ℝ (TangentSpace I x)) (T₀ T₁ T₂ : Submodule ℝ E)
    (Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞)
    (M₀ : TopologicalSpace.Opens ↥T₀) (M₁ : TopologicalSpace.Opens ↥T₁)
    (M₂ : TopologicalSpace.Opens ↥T₂) where
  /-- Basepoint in the `M₀` open ball. -/
  o₀ : M₀
  /-- Basepoint in the `M₁` open ball. -/
  o₁ : M₁
  /-- Basepoint in the `M₂` open ball. -/
  o₂ : M₂
  /-- Inverse chart map `M₀ × (M₁ × M₂) → M`. -/
  ψ_raw : M₀ × (M₁ × M₂) → M
  /-- Identification of `T_q P` with the model space `T₀ × (T₁ × T₂)`. -/
  e_ι : Π q : M₀ × (M₁ × M₂),
    TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q ≃L[ℝ] ↥T₀ × (↥T₁ × ↥T₂)
  /-- Coordinate vector fields on `P = M₀ × (M₁ × M₂)`. -/
  vecP : ↥T₀ × (↥T₁ × ↥T₂) → Π q : M₀ × (M₁ × M₂),
    TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q
  /-- Pushed-forward coordinate vector fields on `Θ.source ⊆ M`. -/
  vecM : ↥T₀ × (↥T₁ × ↥T₂) → Π x : M, TangentSpace I x
  /-- `ψ_raw` maps into `Θ.source`. -/
  hψ_mem : ∀ q, ψ_raw q ∈ Θ.source
  /-- `ψ_raw` is smooth. -/
  hψ_sm : ContMDiff (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I ∞ ψ_raw
  /-- Differential of `ψ_raw` is invertible everywhere. -/
  hψ_inv : ∀ q, (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I ψ_raw q).IsInvertible
  /-- `ψ_raw` is bijective onto `Θ.source`. -/
  hψ_bij : Function.Bijective (fun q ↦ (⟨ψ_raw q, hψ_mem q⟩ : Θ.source))
  /-- Coordinate expression of `vecP`. -/
  hvecP_apply : ∀ c q, vecP c q = (e_ι q).symm c
  /-- Smoothness of `vecP c`. -/
  hvecP_sm : ∀ c, ContMDiff (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
    (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))).tangent ∞ (T% (vecP c))
  /-- Differentiability of `vecM c` on `Θ.source`. -/
  hvecM_mdiffOn : ∀ c, MDiff[Θ.source] (T% (vecM c))
  /-- Coordinate vector fields commute on `P`. -/
  hvecP_bracket : ∀ c c' q,
    mlieBracket (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) (vecP c) (vecP c') q = 0
  /-- `dψ_raw(vecP c) = vecM c ∘ ψ_raw`. -/
  hmfderiv_vecP : ∀ c q,
    mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I ψ_raw q (vecP c q) = vecM c (ψ_raw q)
  /-- `dψ_raw` maps `baseDistribution` onto `D₀`. -/
  hmap_D₀ : ∀ q, Submodule.map
    (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I ψ_raw q).toLinearMap
    (baseDistribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁)) (I₂ := 𝓘(ℝ, ↥T₂)) q) = D₀ (ψ_raw q)
  /-- First projection of `e_ι q`. -/
  he_ι_1 : ∀ q v,
    (e_ι q v).1 = tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 (tripleTangentEquiv q v).1
  /-- Second projection first component of `e_ι q`. -/
  he_ι_21 : ∀ q v,
    (e_ι q v).2.1 = tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1 (tripleTangentEquiv q v).2.1
  /-- Second projection second component of `e_ι q`. -/
  he_ι_22 : ∀ q v,
    (e_ι q v).2.2 = tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2 (tripleTangentEquiv q v).2.2
  /-- Zero equivalence for components under `e_ι q`. -/
  he_ι_zero : ∀ q v,
    ((e_ι q v).1 = 0 ↔ (tripleTangentEquiv q v).1 = 0) ∧
    ((e_ι q v).2.1 = 0 ↔ (tripleTangentEquiv q v).2.1 = 0) ∧
    ((e_ι q v).2.2 = 0 ↔ (tripleTangentEquiv q v).2.2 = 0)

/-- Constructs `PullbackFrameData` from a Frobenius product ball chart `Θ`. -/
theorem mk_pullback_frame_data
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {r : ℝ} (hr : 0 < r)
    (Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞)
    (hΘ_target :
      Θ.target = Metric.ball (0 : T₀) r ×ˢ (Metric.ball (0 : T₁) r ×ˢ Metric.ball (0 : T₂) r))
    (hΘ_D₀ : ∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
      v ∈ D₀ z ↔ (mvfderiv I Θ z v).2.1 = 0 ∧ (mvfderiv I Θ z v).2.2 = 0)
    (hΘ_D₁ : ∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
      v ∈ D₁ z ↔ (mvfderiv I Θ z v).1 = 0 ∧ (mvfderiv I Θ z v).2.2 = 0)
    (hΘ_D₂ : ∀ z ∈ Θ.source, ∀ v : TangentSpace I z,
      v ∈ D₂ z ↔ (mvfderiv I Θ z v).1 = 0 ∧ (mvfderiv I Θ z v).2.1 = 0) :
    let M₀ : TopologicalSpace.Opens ↥T₀ := ⟨Metric.ball (0 : ↥T₀) r, Metric.isOpen_ball⟩
    let M₁ : TopologicalSpace.Opens ↥T₁ := ⟨Metric.ball (0 : ↥T₁) r, Metric.isOpen_ball⟩
    let M₂ : TopologicalSpace.Opens ↥T₂ := ⟨Metric.ball (0 : ↥T₂) r, Metric.isOpen_ball⟩
    ∃ fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂,
      (∀ q, Submodule.map
        (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw q).toLinearMap
        (fiber₁Distribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁)) (I₂ := 𝓘(ℝ, ↥T₂)) q) =
        D₁ (fd.ψ_raw q)) ∧
      (∀ q, Submodule.map
        (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw q).toLinearMap
        (fiber₂Distribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁)) (I₂ := 𝓘(ℝ, ↥T₂)) q) =
        D₂ (fd.ψ_raw q)) ∧
      (∀ c₀ : ↥T₀, ∀ x ∈ Θ.source, fd.vecM (c₀, (0, 0)) x ∈ D₀ x) ∧
      (∀ c₁ : ↥T₁, ∀ x ∈ Θ.source, fd.vecM (0, (c₁, 0)) x ∈ D₁ x) ∧
      (∀ c₂ : ↥T₂, ∀ x ∈ Θ.source, fd.vecM (0, (0, c₂)) x ∈ D₂ x) := by
  let M₀ : TopologicalSpace.Opens ↥T₀ := ⟨Metric.ball (0 : ↥T₀) r, Metric.isOpen_ball⟩
  let M₁ : TopologicalSpace.Opens ↥T₁ := ⟨Metric.ball (0 : ↥T₁) r, Metric.isOpen_ball⟩
  let M₂ : TopologicalSpace.Opens ↥T₂ := ⟨Metric.ball (0 : ↥T₂) r, Metric.isOpen_ball⟩
  let P := M₀ × (M₁ × M₂)
  let I_P := 𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))
  let ι_P : P → ↥T₀ × (↥T₁ × ↥T₂) := fun q ↦ (q.1.1, (q.2.1.1, q.2.2.1))
  have hι_mem : ∀ q : P, ι_P q ∈ Θ.target := fun q ↦ hΘ_target ▸ ⟨q.1.2, q.2.1.2, q.2.2.2⟩
  have hι_sm : ContMDiff I_P 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) ∞ ι_P :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk_space
      ((contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
        (contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_snd)))
  let e_ι (q : P) : TangentSpace I_P q ≃L[ℝ] ↥T₀ × (↥T₁ × ↥T₂) :=
    (tripleTangentEquiv q).trans ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1).prodCongr
      ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1).prodCongr
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2)))
  have hι_mvfderiv : ∀ q : P, mvfderiv I_P ι_P q = (e_ι q).toContinuousLinearMap := fun q ↦ by
    have hsub : ∀ {E_i : Type u} [NormedAddCommGroup E_i] [NormedSpace ℝ E_i]
        {O_i : TopologicalSpace.Opens E_i} (y : O_i),
        HasMFDerivAt 𝓘(ℝ, E_i) 𝓘(ℝ, E_i) (Subtype.val : O_i → E_i) y
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E_i)) y).toContinuousLinearMap := fun y ↦ by
      rw [← mfderiv_subtype_val y]
      exact ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasMFDerivAt I_P 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) ι_P q
        (((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ↥T₀) q.1)
              (TangentSpace (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)) q.2))).prod
          (((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1).toContinuousLinearMap.comp
              ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ↥T₁) q.2.1)
                  (TangentSpace 𝓘(ℝ, ↥T₂) q.2.2)).comp
                (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ↥T₀) q.1)
                  (TangentSpace (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)) q.2)))).prod
            ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2).toContinuousLinearMap.comp
              ((ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ↥T₁) q.2.1)
                  (TangentSpace 𝓘(ℝ, ↥T₂) q.2.2)).comp
                (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ↥T₀) q.1)
                  (TangentSpace (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)) q.2)))))) :=
      hasMFDerivAt_prodMk_space ((hsub q.1).comp q (hasMFDerivAt_fst q))
        (hasMFDerivAt_prodMk_space
          ((hsub q.2.1).comp q ((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)))
          ((hsub q.2.2).comp q ((hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q))))
    apply ContinuousLinearMap.ext; intro v
    have htriple : tripleTangentEquiv q v = (v.1, (v.2.1, v.2.2)) := by
      simp only [tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]
      rfl
    rw [mvfderiv_apply_eq_mfderiv_apply ι_P q v, hd.mfderiv]
    change ((tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 v.1,
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1 v.2.1,
       tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2 v.2.2)) : ↥T₀ × (↥T₁ × ↥T₂)) =
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 (tripleTangentEquiv q v).1,
       (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1 (tripleTangentEquiv q v).2.1,
        tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2 (tripleTangentEquiv q v).2.2))
    rw [htriple]
    rfl
  have hι_inv : ∀ q : P, (mfderiv I_P 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) ι_P q).IsInvertible := fun q ↦
    ⟨e_ι q, ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun (hι_mvfderiv q) v).symm⟩
  let ψ_raw : P → M := fun q ↦ Θ.symm (ι_P q)
  have hψ_mem : ∀ q : P, ψ_raw q ∈ Θ.source := fun q ↦ Θ.map_target (hι_mem q)
  have hΘ_ψ : ∀ q : P, Θ (ψ_raw q) = ι_P q := fun q ↦ Θ.right_inv (hι_mem q)
  have hψ_sm : ContMDiff I_P I ∞ ψ_raw := fun q ↦
    ((Θ.symm.contMDiffOn (ι_P q) (hι_mem q)).contMDiffAt
      (Θ.open_target.mem_nhds (hι_mem q))).comp q (hι_sm q)
  have hΘ_inv : ∀ x ∈ Θ.source,
      (mfderiv I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) Θ x).IsInvertible := fun x hx ↦
    (PartialDiffeomorph.isLocalDiffeomorphAt I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) ∞ Θ hx).isInvertible_mfderiv
      (by simp)
  have hψ_inv : ∀ q : P, (mfderiv I_P I ψ_raw q).IsInvertible := fun q ↦ by
    change (mfderiv I_P I (Θ.symm ∘ ι_P) q).IsInvertible
    rw [mfderiv_comp q (Θ.symm.mdifferentiableAt (by simp) (hι_mem q))
      (hι_sm.mdifferentiableAt (by simp))]
    exact ((PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) I ∞ Θ.symm
      (hι_mem q)).isInvertible_mfderiv (by simp)).comp (hι_inv q)
  have hΘ_mvfderiv_ψ : ∀ (q : P) (v : TangentSpace I_P q),
      mvfderiv I Θ (ψ_raw q) (mfderiv I_P I ψ_raw q v) = e_ι q v := fun q v ↦ by
    have hcomp := congrArg (fun L ↦ L v) (mfderiv_comp q
      (Θ.mdifferentiableAt (by simp) (hψ_mem q)) (hψ_sm.mdifferentiableAt (by simp)))
    have heq : mvfderiv I_P (Θ ∘ ψ_raw) q v = e_ι q v := by
      rw [(funext hΘ_ψ : Θ ∘ ψ_raw = ι_P), hι_mvfderiv q]; rfl
    exact hcomp.symm.trans heq
  have hψ_bij : Function.Bijective (fun q : P ↦ (⟨ψ_raw q, hψ_mem q⟩ : Θ.source)) :=
    ⟨fun q₁ q₂ hq ↦ by
      have hι_eq : ι_P q₁ = ι_P q₂ := by
        rw [← hΘ_ψ q₁, ← hΘ_ψ q₂]; exact congrArg (fun z : Θ.source ↦ Θ z.1) hq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hι_eq))
        (Prod.ext (Subtype.ext (congrArg (fun x ↦ x.2.1) hι_eq))
          (Subtype.ext (congrArg (fun x ↦ x.2.2) hι_eq))),
    fun y ↦ by
      have hyB := hΘ_target ▸ Θ.map_source y.2
      exact ⟨(⟨(Θ y.1).1, hyB.1⟩, (⟨(Θ y.1).2.1, hyB.2.1⟩, ⟨(Θ y.1).2.2, hyB.2.2⟩)),
        Subtype.ext (Θ.left_inv y.2)⟩⟩
  have hmap_sub : ∀ (q : P) (A : Submodule ℝ (TangentSpace I_P q))
      (D_q : Submodule ℝ (TangentSpace I (ψ_raw q))),
      (∀ v, v ∈ A ↔ mfderiv I_P I ψ_raw q v ∈ D_q) →
      Submodule.map (mfderiv I_P I ψ_raw q).toLinearMap A = D_q := by
    intro q A D_q hiff; ext w; simp only [Submodule.mem_map]
    refine ⟨by rintro ⟨v, hv, rfl⟩; exact (hiff v).mp hv, fun hw ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (hψ_inv q).bijective.2 w; exact ⟨v, (hiff v).mpr hw, rfl⟩
  have he_ι_zero : ∀ (q : P) (v : TangentSpace I_P q),
      ((e_ι q v).1 = 0 ↔ (tripleTangentEquiv q v).1 = 0) ∧
      ((e_ι q v).2.1 = 0 ↔ (tripleTangentEquiv q v).2.1 = 0) ∧
      ((e_ι q v).2.2 = 0 ↔ (tripleTangentEquiv q v).2.2 = 0) := fun q v ↦
    ⟨(tangentSpaceOpenEquiv q.1).map_eq_zero_iff, (tangentSpaceOpenEquiv q.2.1).map_eq_zero_iff,
     (tangentSpaceOpenEquiv q.2.2).map_eq_zero_iff⟩
  have hmap_D₀ : ∀ q : P, Submodule.map (mfderiv I_P I ψ_raw q).toLinearMap
      (baseDistribution q) = D₀ (ψ_raw q) := fun q ↦
    hmap_sub q _ _ fun v ↦ by
      rw [hΘ_D₀ _ (hψ_mem q), hΘ_mvfderiv_ψ q v, (he_ι_zero q v).2.1, (he_ι_zero q v).2.2]; rfl
  have hmap_D₁ : ∀ q : P, Submodule.map (mfderiv I_P I ψ_raw q).toLinearMap
      (fiber₁Distribution q) = D₁ (ψ_raw q) := fun q ↦
    hmap_sub q _ _ fun v ↦ by
      rw [hΘ_D₁ _ (hψ_mem q), hΘ_mvfderiv_ψ q v, (he_ι_zero q v).1, (he_ι_zero q v).2.2]; rfl
  have hmap_D₂ : ∀ q : P, Submodule.map (mfderiv I_P I ψ_raw q).toLinearMap
      (fiber₂Distribution q) = D₂ (ψ_raw q) := fun q ↦
    hmap_sub q _ _ fun v ↦ by
      rw [hΘ_D₂ _ (hψ_mem q), hΘ_mvfderiv_ψ q v, (he_ι_zero q v).1, (he_ι_zero q v).2.1]; rfl
  let I_Eprod := 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂))
  let vecP (c : ↥T₀ × (↥T₁ × ↥T₂)) : Π q : P, TangentSpace I_P q :=
    mpullback I_P I_Eprod ι_P (fun _ ↦ c)
  let vecM (c : ↥T₀ × (↥T₁ × ↥T₂)) : Π x : M, TangentSpace I x :=
    mpullback I I_Eprod Θ (fun _ ↦ c)
  have hvecP_apply : ∀ c (q : P), vecP c q = (e_ι q).symm c := fun c q ↦
    (e_ι q).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change (e_ι q).toContinuousLinearMap (vecP c q) = c
      rw [← hι_mvfderiv q, mvfderiv_apply_eq_mfderiv_apply]; exact (hι_inv q).self_apply_inverse c
  have hvecP_sm : ∀ c, ContMDiff I_P I_P.tangent ∞ (T% (vecP c)) := fun c ↦
    ContMDiff.mpullback_vectorField (I := I_P) (I' := I_Eprod) (f := ι_P)
      (V := fun _ : ↥T₀ × (↥T₁ × ↥T₂) ↦ c)
      ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ↥T₀ × (↥T₁ × ↥T₂)) (n := ∞)
        (V := fun _ ↦ c)).mpr contDiff_const) hι_sm hι_inv (by norm_num)
  have hvecM_mdiffOn : ∀ c, MDiff[Θ.source] (T% (vecM c)) := fun c x hx ↦
    (((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ↥T₀ × (↥T₁ × ↥T₂)) (n := ∞)
      (V := fun _ ↦ c)).mpr contDiff_const (Θ x)).mpullback_vectorField_preimage
      ((Θ.contMDiffOn x hx).contMDiffAt (Θ.open_source.mem_nhds hx))
      (hΘ_inv x hx) (by norm_num)).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt
  have hvecP_bracket : ∀ c c' (q : P), mlieBracket I_P (vecP c) (vecP c') q = 0 := fun c c' q ↦ by
    have : IsManifold I_P (minSmoothness ℝ 2) P := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let Vc : Π x : ↥T₀ × (↥T₁ × ↥T₂), TangentSpace I_Eprod x := fun _ ↦ c
    let Vc' : Π x : ↥T₀ × (↥T₁ × ↥T₂), TangentSpace I_Eprod x := fun _ ↦ c'
    have hVc : MDifferentiableAt I_Eprod I_Eprod.tangent
        (fun x : ↥T₀ × (↥T₁ × ↥T₂) ↦ TotalSpace.mk' (↥T₀ × (↥T₁ × ↥T₂)) x (Vc x)) (ι_P q) :=
      ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ↥T₀ × (↥T₁ × ↥T₂)) (n := ∞)
        (V := Vc)).mpr contDiff_const).mdifferentiable (by simp) (ι_P q)
    have hVc' : MDifferentiableAt I_Eprod I_Eprod.tangent
        (fun x : ↥T₀ × (↥T₁ × ↥T₂) ↦ TotalSpace.mk' (↥T₀ × (↥T₁ × ↥T₂)) x (Vc' x)) (ι_P q) :=
      ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ↥T₀ × (↥T₁ × ↥T₂)) (n := ∞)
        (V := Vc')).mpr contDiff_const).mdifferentiable (by simp) (ι_P q)
    have hmb := mpullback_mlieBracket (I := I_P) (I' := I_Eprod) (n := (∞ : ℕ∞ω)) (f := ι_P)
      (V := Vc) (W := Vc') hVc hVc' (hι_sm q) (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
    have h0 : mlieBracket I_Eprod Vc Vc' (ι_P q) = 0 :=
      mlieBracket_const_model_space (𝕜 := ℝ) c c' (ι_P q)
    change mlieBracket I_P (mpullback I_P I_Eprod ι_P Vc) (mpullback I_P I_Eprod ι_P Vc') q = 0
    rw [← hmb, VectorField.mpullback_apply, h0, map_zero]
  have hmfderiv_vecP : ∀ c (q : P), mfderiv I_P I ψ_raw q (vecP c q) = vecM c (ψ_raw q) :=
    fun c q ↦ (hΘ_inv (ψ_raw q) (hψ_mem q)).bijective.1 <| by
      have h1 : mvfderiv I Θ (ψ_raw q) (mfderiv I_P I ψ_raw q (vecP c q)) = c := by
        rw [hΘ_mvfderiv_ψ q (vecP c q), hvecP_apply c q, ContinuousLinearEquiv.apply_symm_apply]
      exact h1.trans ((hΘ_inv (ψ_raw q) (hψ_mem q)).self_apply_inverse c).symm
  have hvecM_D_aux : ∀ {A : Π q : P, Submodule ℝ (TangentSpace I_P q)}
      {D_M : Π x : M, Submodule ℝ (TangentSpace I x)}
      (hmap : ∀ q, Submodule.map (mfderiv I_P I ψ_raw q).toLinearMap (A q) = D_M (ψ_raw q))
      (c : ↥T₀ × (↥T₁ × ↥T₂)) (hc : ∀ q, (e_ι q).symm c ∈ A q) {x : M},
      x ∈ Θ.source → vecM c x ∈ D_M x := by
    intro A D_M hmap c hc x hx
    obtain ⟨q, hq⟩ := hψ_bij.2 ⟨x, hx⟩
    have hqx : ψ_raw q = x := congrArg Subtype.val hq
    rw [← hqx, ← hmfderiv_vecP, ← hmap q]
    exact Submodule.mem_map_of_mem (by rw [hvecP_apply]; exact hc q)
  refine ⟨⟨⟨0, Metric.mem_ball_self hr⟩, ⟨0, Metric.mem_ball_self hr⟩,
      ⟨0, Metric.mem_ball_self hr⟩, ψ_raw, e_ι, vecP, vecM, hψ_mem, hψ_sm, hψ_inv, hψ_bij,
      hvecP_apply, hvecP_sm, hvecM_mdiffOn, hvecP_bracket, hmfderiv_vecP, hmap_D₀,
      fun q v ↦ rfl, fun q v ↦ rfl, fun q v ↦ rfl, he_ι_zero⟩,
    hmap_D₁, hmap_D₂,
    fun c₀ x hx ↦ hvecM_D_aux hmap_D₀ (c₀, (0, 0)) (fun q ↦
      ⟨(he_ι_zero q _).2.1.mp (by simp), (he_ι_zero q _).2.2.mp (by simp)⟩) hx,
    fun c₁ x hx ↦ hvecM_D_aux hmap_D₁ (0, (c₁, 0)) (fun q ↦
      ⟨(he_ι_zero q _).1.mp (by simp), (he_ι_zero q _).2.2.mp (by simp)⟩) hx,
    fun c₂ x hx ↦ hvecM_D_aux hmap_D₂ (0, (0, c₂)) (fun q ↦
      ⟨(he_ι_zero q _).1.mp (by simp), (he_ι_zero q _).2.1.mp (by simp)⟩) hx⟩

/-- A smooth function with vanishing derivatives along the base slice `M₀` is independent of the
`M₀` coordinate. -/
theorem slice_const_base
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} [PreconnectedSpace M₀]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    {g : M₀ × (M₁ × M₂) → ℝ}
    (hg : MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g)
    (h0 : ∀ q (c₀ : ↥T₀), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
      (fd.vecP (c₀, (0, 0)) q) = 0)
    (q : M₀ × (M₁ × M₂)) : g q = g (fd.o₀, q.2) :=
  const_along_slice hg (fun q₀ : M₀ ↦ (q₀, q.2)) (contMDiff_id.prodMk contMDiff_const)
    (fun c₀ ↦ (c₀, (0, 0))) (fun q₀ v₀ ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q₀ v₀,
      (fd.e_ι (q₀, q.2)).injective (by
        have ht := hasMFDerivAt_triple_prod_eq (hasMFDerivAt_id q₀)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₀)) (I' := 𝓘(ℝ, ↥T₁)) q.2.1 q₀)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₀)) (I' := 𝓘(ℝ, ↥T₂)) q.2.2 q₀) v₀
        dsimp only [id_eq] at ht
        simp only [ContinuousLinearMap.id_apply, zero_apply] at ht
        rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [fd.he_ι_1]; exact congrArg (tangentSpaceOpenEquiv q₀) (congrArg Prod.fst ht)
        · exact (fd.he_ι_zero _ _).2.1.mpr (congrArg (fun p ↦ p.2.1) ht)
        · exact (fd.he_ι_zero _ _).2.2.mpr (congrArg (fun p ↦ p.2.2) ht))⟩)
    h0 q.1 fd.o₀

/-- A smooth function with vanishing derivatives along the first fiber `M₁` is independent of the
`M₁` coordinate. -/
theorem slice_const_fib₁
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} [PreconnectedSpace M₁]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    {g : M₀ × (M₁ × M₂) → ℝ}
    (hg : MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g)
    (h0 : ∀ q (c₁ : ↥T₁), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
      (fd.vecP (0, (c₁, 0)) q) = 0)
    (q : M₀ × (M₁ × M₂)) : g q = g (q.1, (fd.o₁, q.2.2)) :=
  const_along_slice hg (fun q₁ : M₁ ↦ (q.1, (q₁, q.2.2)))
    (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const))
    (fun c₁ ↦ (0, (c₁, 0))) (fun q₁ v₁ ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q₁ v₁,
      (fd.e_ι (q.1, (q₁, q.2.2))).injective (by
        have ht := hasMFDerivAt_triple_prod_eq
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₁)) (I' := 𝓘(ℝ, ↥T₀)) q.1 q₁)
          (hasMFDerivAt_id q₁)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₁)) (I' := 𝓘(ℝ, ↥T₂)) q.2.2 q₁) v₁
        dsimp only [id_eq] at ht
        simp only [ContinuousLinearMap.id_apply, zero_apply] at ht
        rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (fd.he_ι_zero _ _).1.mpr (congrArg Prod.fst ht)
        · rw [fd.he_ι_21]; exact congrArg (tangentSpaceOpenEquiv q₁) (congrArg (fun x ↦ x.2.1) ht)
        · exact (fd.he_ι_zero _ _).2.2.mpr (congrArg (fun x ↦ x.2.2) ht))⟩)
    h0 q.2.1 fd.o₁

/-- A smooth function with vanishing derivatives along the second fiber `M₂` is independent of the
`M₂` coordinate. -/
theorem slice_const_fib₂
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} [PreconnectedSpace M₂]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    {g : M₀ × (M₁ × M₂) → ℝ}
    (hg : MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g)
    (h0 : ∀ q (c₂ : ↥T₂), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
      (fd.vecP (0, (0, c₂)) q) = 0)
    (q : M₀ × (M₁ × M₂)) : g q = g (q.1, (q.2.1, fd.o₂)) :=
  const_along_slice hg (fun q₂ : M₂ ↦ (q.1, (q.2.1, q₂)))
    (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
    (fun c₂ ↦ (0, (0, c₂))) (fun q₂ v₂ ↦ ⟨tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q₂ v₂,
      (fd.e_ι (q.1, (q.2.1, q₂))).injective (by
        have ht := hasMFDerivAt_triple_prod_eq
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₂)) (I' := 𝓘(ℝ, ↥T₀)) q.1 q₂)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₂)) (I' := 𝓘(ℝ, ↥T₁)) q.2.1 q₂)
          (hasMFDerivAt_id q₂) v₂
        dsimp only [id_eq] at ht
        simp only [ContinuousLinearMap.id_apply, zero_apply] at ht
        rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (fd.he_ι_zero _ _).1.mpr (congrArg Prod.fst ht)
        · exact (fd.he_ι_zero _ _).2.1.mpr (congrArg (fun x ↦ x.2.1) ht)
        · rw [fd.he_ι_22]
          exact congrArg (tangentSpaceOpenEquiv q₂) (congrArg (fun x ↦ x.2.2) ht))⟩)
    h0 q.2.2 fd.o₂

end FrobeniusChartAndPullbackFrame

end Papers.arxiv_1611_08469

end
