module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hakan Mete Taştan, "Biwarped product
   submanifolds of a K\"{a}hler manifold", arXiv:1611.08469, https://arxiv.org/abs/1611.08469.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1611_08469.BiwarpedSplittingChart

import PaperLib.Geometry.Riemannian.IsometricEmbedding
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Local Biwarped Product Splitting from Spherical and Autoparallel Distributions

Proof of the Dillen–Nölker local multiply-warped product splitting theorem for three orthogonal
distributions `TM = 𝒟₀ ⊕ 𝒟₁ ⊕ 𝒟₂` (`dillenNolker_local_biwarped_splitting`, Remark 5.1), verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1611_08469.dillenNolker_local_biwarped_splitting`: local isometric splitting of
  `TM = 𝒟₀ ⊕ 𝒟₁ ⊕ 𝒟₂` into a biwarped product `M₀ ×_{f₁} M₁ ×_{f₂} M₂` when `𝒟₁, 𝒟₂` are
  spherical and `𝒟₀ ⊕ 𝒟₂`, `𝒟₀ ⊕ 𝒟₁` are autoparallel.

## Source correspondence

From `main.tex` (`arXiv:1611.08469v1`, Section 5, Remark 5.1; Dillen–Nölker 1993,
*J. Reine Angew. Math.* 435, Remark 2.1): `dillenNolker_local_biwarped_splitting`.

-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TauCeti TauCeti.Manifold
  VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1611_08469

universe u

section BiwarpedSplittingProof

private lemma splitting_decompose_three_sup {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D₀ D₁ D₂ : Submodule ℝ V} (htop : D₀ ⊔ D₁ ⊔ D₂ = ⊤) (v : V) :
    ∃ v₀ ∈ D₀, ∃ v₁ ∈ D₁, ∃ v₂ ∈ D₂, v = v₀ + v₁ + v₂ := by
  obtain ⟨w, hw, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : v ∈ _)
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨v₀, hv₀, v₁, hv₁, v₂, hv₂, rfl⟩

private lemma slice_const_fib₂_of_vanish_fib₁
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦
      TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (hiso : IsLocalRiemannianIsometry (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw)
    (hmpull : ∀ c, mpullback (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw (fd.vecM c) =
      fd.vecP c)
    (hvecM_D₀ : ∀ c₀ : ↥T₀, ∀ x ∈ Θ.source, fd.vecM (c₀, (0, 0)) x ∈ D₀ x)
    {V : Type u} (emb : V → ↥T₀ × (↥T₁ × ↥T₂))
    {D_v D_w : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hMv : ∀ v : V, ∀ x ∈ Θ.source, fd.vecM (emb v) x ∈ D_v x)
    (ho0v : ∀ x u v, u ∈ D₀ x → v ∈ D_v x → inner ℝ u v = 0)
    (howv : ∀ x u v, u ∈ D_w x → v ∈ D_v x → inner ℝ u v = 0)
    (hAuto_w : IsAutoparallel I (fun x ↦ D₀ x ⊔ D_w x))
    (c₀ d₀ : ↥T₀) (v : V) (q : M₀ × (M₁ × M₂)) :
    mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
      (fun r ↦ inner ℝ (fd.vecP (c₀, (0, 0)) r) (fd.vecP (d₀, (0, 0)) r)) q (fd.vecP (emb v) q) =
      0 := by
  have : IsManifold I 2 M := inferInstance
  have : IsManifold (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 2 (M₀ × (M₁ × M₂)) :=
    inferInstance
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 1
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hvecP_md : ∀ c, MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
      (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))).tangent (T% (fd.vecP c)) :=
    fun c ↦ (fd.hvecP_sm c).mdifferentiable (by simp)
  have horth : ∀ (a₀ : ↥T₀) (r : M₀ × (M₁ × M₂)),
      inner ℝ (fd.vecP (a₀, (0, 0)) r) (fd.vecP (emb v) r) = 0 := fun a₀ r ↦ by
    rw [← hiso.inner_mfderiv r, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact ho0v _ _ _ (hvecM_D₀ a₀ _ (fd.hψ_mem r)) (hMv v _ (fd.hψ_mem r))
  rw [koszul_pullback_frame hiso Θ.open_source fd.hψ_mem hvecP_md fd.hvecM_mdiffOn
    fd.hvecP_bracket fd.hmfderiv_vecP hmpull (c₀, (0, 0)) (d₀, (0, 0)) (emb v) q (horth d₀)
    (fun r ↦ by rw [real_inner_comm]; exact horth c₀ r)]
  obtain ⟨a₀, ha₀, aw, haw, ha_eq⟩ := Submodule.mem_sup.mp
    (hAuto_w Θ.open_source (fd.vecM (d₀, (0, 0)))
      (fun _ hx ↦ Submodule.mem_sup_left (hvecM_D₀ d₀ _ hx)) (fd.ψ_raw q) (fd.hψ_mem q)
      (fd.hvecM_mdiffOn _) _ (Submodule.mem_sup_left (hvecM_D₀ c₀ _ (fd.hψ_mem q))))
  rw [← ha_eq, inner_add_left, ho0v _ a₀ _ ha₀ (hMv v _ (fd.hψ_mem q)),
    howv _ aw _ haw (hMv v _ (fd.hψ_mem q)), add_zero, mul_zero]

private structure WarpedFactorSetup
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (V W : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  emb : V → ↥T₀ × (↥T₁ × ↥T₂)
  oth : W → ↥T₀ × (↥T₁ × ↥T₂)
  slice : M₀ × (M₁ × M₂) → M₀ × (M₁ × M₂)
  D_sph : Π x : M, Submodule ℝ (TangentSpace I x)
  D_oth : Π x : M, Submodule ℝ (TangentSpace I x)
  H_sph : Π x : M, TangentSpace I x
  e_v : V
  he_ne : ∀ q, fd.vecP (emb e_v) q ≠ 0
  hM_sph : ∀ v : V, ∀ x ∈ Θ.source, fd.vecM (emb v) x ∈ D_sph x
  hM_oth : ∀ w : W, ∀ x ∈ Θ.source, fd.vecM (oth w) x ∈ D_oth x
  ho0s : ∀ x u v, u ∈ D₀ x → v ∈ D_sph x → inner ℝ u v = 0
  ho0o : ∀ x u v, u ∈ D₀ x → v ∈ D_oth x → inner ℝ u v = 0
  hoso : ∀ x u v, u ∈ D_sph x → v ∈ D_oth x → inner ℝ u v = 0
  htop : ∀ x, D₀ x ⊔ D_sph x ⊔ D_oth x = ⊤
  hSph : IsSphericalDist I D_sph H_sph
  hAuto_s : IsAutoparallel I (fun x ↦ D₀ x ⊔ D_sph x)

private lemma warped_deriv_oth_base
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦
      TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    {fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂}
    (hiso : IsLocalRiemannianIsometry (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw)
    (hmpull : ∀ c,
      mpullback (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw (fd.vecM c) = fd.vecP c)
    (hvecM_D₀ : ∀ c₀ : ↥T₀, ∀ x ∈ Θ.source, fd.vecM (c₀, (0, 0)) x ∈ D₀ x)
    {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ws : WarpedFactorSetup fd V W) :
    (∀ (v₁ v₂ : V) (w : W) (q : M₀ × (M₁ × M₂)),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (ws.emb v₁) r) (fd.vecP (ws.emb v₂) r)) q
        (fd.vecP (ws.oth w) q) = 0) ∧
    (∀ (v₁ v₂ : V) (c₀ : ↥T₀) (q : M₀ × (M₁ × M₂)),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (ws.emb v₁) r) (fd.vecP (ws.emb v₂) r)) q
        (fd.vecP (c₀, (0, 0)) q) =
        -2 * inner ℝ (fd.vecP (ws.emb v₁) q) (fd.vecP (ws.emb v₂) q) *
          inner ℝ (ws.H_sph (fd.ψ_raw q)) (fd.vecM (c₀, (0, 0)) (fd.ψ_raw q))) ∧
    (∀ q, ws.H_sph (fd.ψ_raw q) ∈ D₀ (fd.ψ_raw q)) := by
  let P := M₀ × (M₁ × M₂)
  let I_P := 𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))
  have : IsManifold I_P 2 P := inferInstance
  have : IsManifold I 2 M := inferInstance
  have : IsContMDiffRiemannianBundle I_P 1 (↥T₀ × (↥T₁ × ↥T₂)) (fun q : P ↦ TangentSpace I_P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hvecP_md : ∀ c, MDifferentiable I_P I_P.tangent (T% (fd.vecP c)) :=
    fun c ↦ (fd.hvecP_sm c).mdifferentiable (by simp)
  have horth_0s : ∀ c₀ v r, inner ℝ (fd.vecP (c₀, (0, 0)) r) (fd.vecP (ws.emb v) r) = 0 := by
    intro c₀ v r; rw [← hiso.inner_mfderiv r, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact ws.ho0s _ _ _ (hvecM_D₀ c₀ _ (fd.hψ_mem r)) (ws.hM_sph v _ (fd.hψ_mem r))
  have horth_so : ∀ v w r, inner ℝ (fd.vecP (ws.emb v) r) (fd.vecP (ws.oth w) r) = 0 := by
    intro v w r; rw [← hiso.inner_mfderiv r, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact ws.hoso _ _ _ (ws.hM_sph v _ (fd.hψ_mem r)) (ws.hM_oth w _ (fd.hψ_mem r))
  refine ⟨fun v₁ v₂ w q ↦ ?_, fun v₁ v₂ c₀ q ↦ ?_, fun q ↦ ?_⟩
  · rw [koszul_pullback_frame hiso Θ.open_source fd.hψ_mem hvecP_md fd.hvecM_mdiffOn
      fd.hvecP_bracket fd.hmfderiv_vecP hmpull (ws.emb v₁) (ws.emb v₂) (ws.oth w) q
      (horth_so v₂ w) (fun r ↦ by rw [real_inner_comm]; exact horth_so v₁ w r)]
    obtain ⟨a₀, ha₀, as, has, ha_eq⟩ := Submodule.mem_sup.mp (ws.hAuto_s Θ.open_source
      (fd.vecM (ws.emb v₂)) (fun x hx ↦ Submodule.mem_sup_right (ws.hM_sph v₂ x hx)) (fd.ψ_raw q)
      (fd.hψ_mem q) (fd.hvecM_mdiffOn _) _ (Submodule.mem_sup_right (ws.hM_sph v₁ _ (fd.hψ_mem q))))
    rw [← ha_eq, inner_add_left, ws.ho0o _ a₀ _ ha₀ (ws.hM_oth w _ (fd.hψ_mem q)),
      ws.hoso _ as _ has (ws.hM_oth w _ (fd.hψ_mem q)), add_zero, mul_zero]
  · rw [koszul_pullback_frame hiso Θ.open_source fd.hψ_mem hvecP_md fd.hvecM_mdiffOn
      fd.hvecP_bracket fd.hmfderiv_vecP hmpull (ws.emb v₁) (ws.emb v₂) (c₀, (0, 0)) q
      (fun r ↦ by rw [real_inner_comm]; exact horth_0s c₀ v₂ r) (horth_0s c₀ v₁)]
    have humb := ws.hSph.1.2 Θ.open_source (fd.vecM (ws.emb v₁)) (fd.vecM (ws.emb v₂))
      (ws.hM_sph v₁) (ws.hM_sph v₂) (fd.hvecM_mdiffOn _) (fd.hvecM_mdiffOn _) (fd.ψ_raw q)
      (fd.hψ_mem q) _ (((ws.D_sph (fd.ψ_raw q)).mem_orthogonal' _).mpr fun u hu ↦
        ws.ho0s _ _ _ (hvecM_D₀ c₀ _ (fd.hψ_mem q)) hu)
    have hin : inner ℝ (fd.vecM (ws.emb v₁) (fd.ψ_raw q)) (fd.vecM (ws.emb v₂) (fd.ψ_raw q)) =
        inner ℝ (fd.vecP (ws.emb v₁) q) (fd.vecP (ws.emb v₂) q) := by
      rw [← fd.hmfderiv_vecP, ← fd.hmfderiv_vecP, hiso.inner_mfderiv]
    rw [humb, hin]; ring
  · obtain ⟨h₀, hh₀, hs, hhs, ho, hho, hh_eq⟩ :=
      splitting_decompose_three_sup (ws.htop (fd.ψ_raw q)) (ws.H_sph (fd.ψ_raw q))
    have hhs0 : inner ℝ hs hs = 0 := by
      have h := Submodule.inner_right_of_mem_orthogonal hhs (ws.hSph.1.1 (fd.ψ_raw q))
      rw [hh_eq, inner_add_right, inner_add_right, real_inner_comm h₀ hs,
        ws.ho0s _ h₀ hs hh₀ hhs, ws.hoso _ hs ho hhs hho] at h; linarith
    have hho0 : inner ℝ ho ho = 0 := by
      have humb := ws.hSph.1.2 Θ.open_source (fd.vecM (ws.emb ws.e_v)) (fd.vecM (ws.emb ws.e_v))
        (ws.hM_sph ws.e_v) (ws.hM_sph ws.e_v) (fd.hvecM_mdiffOn _) (fd.hvecM_mdiffOn _)
        (fd.ψ_raw q) (fd.hψ_mem q) ho (((ws.D_sph (fd.ψ_raw q)).mem_orthogonal' ho).mpr
          fun u hu ↦ by rw [real_inner_comm]; exact ws.hoso _ u ho hu hho)
      obtain ⟨a₀, ha₀, as, has, ha_eq⟩ := Submodule.mem_sup.mp (ws.hAuto_s Θ.open_source
        (fd.vecM (ws.emb ws.e_v)) (fun x hx ↦ Submodule.mem_sup_right (ws.hM_sph ws.e_v x hx))
        (fd.ψ_raw q) (fd.hψ_mem q) (fd.hvecM_mdiffOn _) _
        (Submodule.mem_sup_right (ws.hM_sph ws.e_v _ (fd.hψ_mem q))))
      have hzero : inner ℝ (leviCivitaConnection I M (fd.vecM (ws.emb ws.e_v)) (fd.ψ_raw q)
          (fd.vecM (ws.emb ws.e_v) (fd.ψ_raw q))) ho = 0 := by
        rw [← ha_eq, inner_add_left, ws.ho0o _ a₀ ho ha₀ hho, ws.hoso _ as ho has hho, add_zero]
      have hpos : 0 < inner ℝ (fd.vecM (ws.emb ws.e_v) (fd.ψ_raw q))
          (fd.vecM (ws.emb ws.e_v) (fd.ψ_raw q)) := by
        rw [← fd.hmfderiv_vecP, hiso.inner_mfderiv]; exact real_inner_self_pos.mpr (ws.he_ne q)
      rw [hzero] at humb
      have hH_ho := (mul_eq_zero.mp humb.symm).resolve_left hpos.ne'
      rw [hh_eq, inner_add_left, inner_add_left, ws.ho0o _ h₀ ho hh₀ hho,
        ws.hoso _ hs ho hhs hho] at hH_ho; linarith
    rw [hh_eq, inner_self_eq_zero.mp hhs0, inner_self_eq_zero.mp hho0, add_zero, add_zero]
    exact hh₀

private lemma warped_alpha_deriv_emb_oth
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦
      TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (hiso : IsLocalRiemannianIsometry (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw)
    (hmpull : ∀ c,
      mpullback (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw (fd.vecM c) = fd.vecP c)
    (hvecM_D₀ : ∀ c₀ : ↥T₀, ∀ x ∈ Θ.source, fd.vecM (c₀, (0, 0)) x ∈ D₀ x)
    {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ws : WarpedFactorSetup fd V W)
    (hbase_emb : ∀ (c₀ d₀ : ↥T₀) (v : V) (q),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (c₀, (0, 0)) r) (fd.vecP (d₀, (0, 0)) r)) q
        (fd.vecP (ws.emb v) q) = 0)
    (hderiv_oth : ∀ (v₁ v₂ : V) (w : W) (q : M₀ × (M₁ × M₂)),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (ws.emb v₁) r) (fd.vecP (ws.emb v₂) r)) q
        (fd.vecP (ws.oth w) q) = 0)
    (hderiv_base : ∀ (v₁ v₂ : V) (c₀ : ↥T₀) (q : M₀ × (M₁ × M₂)),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (ws.emb v₁) r) (fd.vecP (ws.emb v₂) r)) q
        (fd.vecP (c₀, (0, 0)) q) =
        -2 * inner ℝ (fd.vecP (ws.emb v₁) q) (fd.vecP (ws.emb v₂) q) *
          inner ℝ (ws.H_sph (fd.ψ_raw q)) (fd.vecM (c₀, (0, 0)) (fd.ψ_raw q)))
    (hH_D₀ : ∀ q, ws.H_sph (fd.ψ_raw q) ∈ D₀ (fd.ψ_raw q)) :
    let φ : M₀ × (M₁ × M₂) → ℝ :=
      fun q ↦ inner ℝ (fd.vecP (ws.emb ws.e_v) q) (fd.vecP (ws.emb ws.e_v) q)
    let α : ↥T₀ → M₀ × (M₁ × M₂) → ℝ := fun c₀ q ↦
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) φ q (fd.vecP (c₀, (0, 0)) q) / φ q
    (∀ (c₀ : ↥T₀) (q : M₀ × (M₁ × M₂)),
      α c₀ q = -2 * inner ℝ (ws.H_sph (fd.ψ_raw q)) (fd.vecM (c₀, (0, 0)) (fd.ψ_raw q))) ∧
    (∀ c₀ : ↥T₀, MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) (α c₀)) ∧
    (∀ (c₀ : ↥T₀) (q) (w : W),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) (α c₀) q (fd.vecP (ws.oth w) q) = 0) ∧
    (∀ (c₀ : ↥T₀) (q) (v : V),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) (α c₀) q
        (fd.vecP (ws.emb v) q) = 0) := by
  let P := M₀ × (M₁ × M₂)
  let I_P := 𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))
  have : IsManifold I_P 2 P := inferInstance
  have : IsManifold I 2 M := inferInstance
  have : IsContMDiffRiemannianBundle I_P 1 (↥T₀ × (↥T₁ × ↥T₂)) (fun q : P ↦ TangentSpace I_P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have htor_P := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection I_P P)).2 (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I_P)
  rw [CovariantDerivative.isTorsionFree_iff] at htor_P
  have hvecP_md : ∀ c, MDifferentiable I_P I_P.tangent (T% (fd.vecP c)) :=
    fun c ↦ (fd.hvecP_sm c).mdifferentiable (by simp)
  let φ : P → ℝ := fun q ↦ inner ℝ (fd.vecP (ws.emb ws.e_v) q) (fd.vecP (ws.emb ws.e_v) q)
  have hφ_sm : ContMDiff I_P 𝓘(ℝ, ℝ) ∞ φ :=
    ContMDiff.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
      (E := fun q : P ↦ TangentSpace I_P q) (b := id) (fd.hvecP_sm _) (fd.hvecP_sm _)
  have hφ_pos : ∀ q : P, 0 < φ q := fun q ↦ real_inner_self_pos.mpr (ws.he_ne q)
  let H_P : Π q : P, TangentSpace I_P q := mpullback I_P I fd.ψ_raw ws.H_sph
  have hH_P_md : MDifferentiable I_P I_P.tangent (T% H_P) :=
    fun q ↦ hiso.mdifferentiableAt_mpullback (ws.hSph.2.1 _)
  let α : ↥T₀ → P → ℝ := fun c₀ q ↦ mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q
  have hα_eq : ∀ (c₀ : ↥T₀) (q : P),
      α c₀ q = -2 * inner ℝ (ws.H_sph (fd.ψ_raw q)) (fd.vecM (c₀, (0, 0)) (fd.ψ_raw q)) := by
    intro c₀ q; change mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q = _
    have hφ_eq : inner ℝ (fd.vecP (ws.emb ws.e_v) q) (fd.vecP (ws.emb ws.e_v) q) = φ q := rfl
    rw [hderiv_base ws.e_v ws.e_v c₀ q, hφ_eq]; field_simp [(hφ_pos q).ne']
  have hα_md : ∀ c₀ : ↥T₀, MDifferentiable I_P 𝓘(ℝ, ℝ) (α c₀) := fun c₀ q ↦
    ((TauCeti.mdifferentiableAt_mvfderiv_apply (hφ_sm q) (by simp)
      (hvecP_md (c₀, (0, 0)) q)).hasMFDerivAt.div
      ((hφ_sm.mdifferentiable (by simp)) q).hasMFDerivAt (hφ_pos q).ne').mdifferentiableAt
  refine ⟨hα_eq, hα_md, fun c₀ q w ↦ ?_, fun c₀ q v ↦ ?_⟩
  · have hcomm := TauCeti.mvfderiv_div_mvfderiv_sub_eq_mlieBracket (hφ_sm q) (by simp)
      (hvecP_md (ws.oth w) q) (hvecP_md (c₀, (0, 0)) q) (hφ_pos q).ne'
    have h0 : (fun r ↦ mvfderiv I_P φ r (fd.vecP (ws.oth w) r) / φ r) = fun _ ↦ 0 :=
      funext fun r ↦ by rw [hderiv_oth ws.e_v ws.e_v w r, zero_div]
    rw [h0] at hcomm
    have h0' : mvfderiv I_P (fun _ : P ↦ (0 : ℝ)) q (fd.vecP (c₀, (0, 0)) q) = 0 := by
      rw [mvfderiv_const, zero_apply]
    rw [h0', sub_zero, fd.hvecP_bracket, map_zero, zero_div] at hcomm; exact hcomm
  · have hα_eq' : ∀ (c₀ : ↥T₀) (q : P),
        mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q =
          -2 * inner ℝ (H_P q) (fd.vecP (c₀, (0, 0)) q) := fun c₀ q ↦ by
      have h1 : α c₀ q = -2 * inner ℝ (ws.H_sph (fd.ψ_raw q))
          (fd.vecM (c₀, (0, 0)) (fd.ψ_raw q)) := hα_eq c₀ q
      change mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q = _ at h1
      rw [h1, ← hmpull (c₀, (0, 0))]
      exact congrArg (-2 * ·) (hiso.inner_mpullback ws.H_sph (fd.vecM (c₀, (0, 0))) q).symm
    have hfun : (fun r ↦ mvfderiv I_P φ r (fd.vecP (c₀, (0, 0)) r) / φ r) =
        fun r ↦ -2 * inner ℝ (H_P r) (fd.vecP (c₀, (0, 0)) r) := funext (hα_eq' c₀)
    change mvfderiv I_P (fun r ↦ mvfderiv I_P φ r (fd.vecP (c₀, (0, 0)) r) / φ r) q
      (fd.vecP (ws.emb v) q) = 0
    rw [hfun]
    have hin_md : MDifferentiableAt I_P 𝓘(ℝ, ℝ)
        (fun r ↦ inner ℝ (H_P r) (fd.vecP (c₀, (0, 0)) r)) q :=
      MDifferentiableAt.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
        (E := fun r : P ↦ TangentSpace I_P r) (b := id) (hH_P_md q) (hvecP_md (c₀, (0, 0)) q)
    have hprod := metricProductRule_mvfderiv (hH_P_md q) (hvecP_md (c₀, (0, 0)) q)
      (hvecP_md (ws.emb v) q)
    have hterm1 : inner ℝ (leviCivitaConnection I_P P H_P q (fd.vecP (ws.emb v) q))
        (fd.vecP (c₀, (0, 0)) q) = 0 := by
      rw [← hiso.inner_mfderiv q, hiso.mfderiv_leviCivitaConnection_mpullback (ws.hSph.2.1 _),
        fd.hmfderiv_vecP, fd.hmfderiv_vecP]
      exact ws.hSph.2.2 (fd.ψ_raw q) _ _ (ws.hM_sph v _ (fd.hψ_mem q))
        (((ws.D_sph (fd.ψ_raw q)).mem_orthogonal' _).mpr fun u hu ↦
          ws.ho0s _ _ _ (hvecM_D₀ c₀ _ (fd.hψ_mem q)) hu)
    have horth_0s : ∀ a₀ r, inner ℝ (fd.vecP (a₀, (0, 0)) r) (fd.vecP (ws.emb v) r) = 0 := by
      intro a₀ r; rw [← hiso.inner_mfderiv r, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
      exact ws.ho0s _ _ _ (hvecM_D₀ a₀ _ (fd.hψ_mem r)) (ws.hM_sph v _ (fd.hψ_mem r))
    have hterm2 : inner ℝ (leviCivitaConnection I_P P (fd.vecP (c₀, (0, 0))) q
        (fd.vecP (ws.emb v) q)) (H_P q) = 0 := by
      have hbr0 := htor_P (hvecP_md (ws.emb v) q) (hvecP_md (c₀, (0, 0)) q)
      rw [fd.hvecP_bracket, sub_eq_zero] at hbr0; rw [hbr0]
      have hHP_base : H_P q ∈ baseDistribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁))
          (I₂ := 𝓘(ℝ, ↥T₂)) q := by
        have hmem : mfderiv I_P I fd.ψ_raw q (H_P q) ∈ D₀ (fd.ψ_raw q) := by
          rw [hiso.mfderiv_apply_mpullback]; exact hH_D₀ q
        rw [← fd.hmap_D₀ q, Submodule.mem_map] at hmem
        obtain ⟨u, hu, hu_eq⟩ := hmem; rwa [← hiso.mfderiv_injective q hu_eq]
      let d₀ : ↥T₀ := (fd.e_ι q (H_P q)).1
      have hHP_eq : H_P q = fd.vecP (d₀, (0, 0)) q := (fd.e_ι q).injective <| by
        rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext rfl (Prod.ext ((fd.he_ι_zero q (H_P q)).2.1.mpr hHP_base.1)
          ((fd.he_ι_zero q (H_P q)).2.2.mpr hHP_base.2))
      rw [hHP_eq]
      exact inner_leviCivita_eq_zero_of_bracket_zero (hvecP_md (c₀, (0, 0)) q)
        (hvecP_md (ws.emb v) q) (hvecP_md (d₀, (0, 0)) q)
        (fun r ↦ by rw [real_inner_comm]; exact horth_0s d₀ r) (horth_0s c₀)
        (hbase_emb d₀ c₀ v q) (fd.hvecP_bracket _ _ q) (fd.hvecP_bracket _ _ q)
        (fd.hvecP_bracket _ _ q)
    rw [hterm1, hterm2, add_zero] at hprod
    have h1 := congrArg (fun L ↦ L (fd.vecP (ws.emb v) q))
      (TauCeti.mvfderiv_const_smul hin_md (-2 : ℝ))
    simp only [smul_apply, smul_eq_mul] at h1
    change mvfderiv I_P (fun r ↦ -2 * inner ℝ (H_P r) (fd.vecP (c₀, (0, 0)) r)) q
      (fd.vecP (ws.emb v) q) = 0
    rw [h1, hprod, mul_zero]

private lemma warped_quot_deriv_base
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    {φ : M₀ × (M₁ × M₂) → ℝ} (hφ_sm : ContMDiff (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
      𝓘(ℝ, ℝ) ∞ φ) (hφ_pos : ∀ q, 0 < φ q)
    {α : ↥T₀ → M₀ × (M₁ × M₂) → ℝ}
    (hφ_d : ∀ q c₀,
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) φ q (fd.vecP (c₀, (0, 0)) q) =
        φ q * α c₀ q)
    (hα_const : ∀ c₀ q, α c₀ q = α c₀ (q.1, (fd.o₁, fd.o₂)))
    {g : M₀ × (M₁ × M₂) → ℝ}
    (hg_md : MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g)
    (hg_d : ∀ r c₀, mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g r
      (fd.vecP (c₀, (0, 0)) r) = g r * α c₀ r)
    (r : M₀ × (M₁ × M₂)) (c₀ : ↥T₀) :
    mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
      (fun s ↦ g s / φ (s.1, (fd.o₁, fd.o₂))) r (fd.vecP (c₀, (0, 0)) r) = 0 := by
  let P := M₀ × (M₁ × M₂)
  let I_P := 𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))
  let ψ_φ : P → ℝ := fun q ↦ φ (q.1, (fd.o₁, fd.o₂))
  have hι₀_sm : ContMDiff 𝓘(ℝ, ↥T₀) I_P ∞ (fun q₀ : M₀ ↦ (q₀, (fd.o₁, fd.o₂))) :=
    contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  have hψ_φ_sm : ContMDiff I_P 𝓘(ℝ, ℝ) ∞ ψ_φ := hφ_sm.comp (hι₀_sm.comp contMDiff_fst)
  have hψ_φ_deriv : mvfderiv I_P ψ_φ r (fd.vecP (c₀, (0, 0)) r) = ψ_φ r * α c₀ r := by
    have hcomp := (((hφ_sm.mdifferentiableAt (by simp)).hasMFDerivAt).comp r
      (((hι₀_sm.mdifferentiableAt (by simp)).hasMFDerivAt).comp r
        (hasMFDerivAt_fst (I := 𝓘(ℝ, ↥T₀)) (I' := 𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)) r))).mfderiv
    let fst_v : TangentSpace 𝓘(ℝ, ↥T₀) r.1 :=
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ↥T₀) r.1)
        (TangentSpace (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)) r.2)) (fd.vecP (c₀, (0, 0)) r)
    have hfst_eq : tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) r.1 fst_v = c₀ := by
      have h1 : fst_v = (tripleTangentEquiv r (fd.vecP (c₀, (0, 0)) r)).1 := by
        simp only [fst_v, tripleTangentEquiv_apply, tangentSpaceProdEquiv_apply]; rfl
      rw [h1, ← fd.he_ι_1, fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hvec_eq : mfderiv 𝓘(ℝ, ↥T₀) I_P (fun q₀ : M₀ ↦ (q₀, (fd.o₁, fd.o₂))) r.1 fst_v =
        fd.vecP (c₀, (0, 0)) (r.1, (fd.o₁, fd.o₂)) :=
      (fd.e_ι (r.1, (fd.o₁, fd.o₂))).injective <| by
        have ht := hasMFDerivAt_triple_prod_eq (hasMFDerivAt_id r.1)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₀)) (I' := 𝓘(ℝ, ↥T₁)) fd.o₁ r.1)
          (hasMFDerivAt_const (I := 𝓘(ℝ, ↥T₀)) (I' := 𝓘(ℝ, ↥T₂)) fd.o₂ r.1) fst_v
        dsimp only [id_eq] at ht
        simp only [ContinuousLinearMap.id_apply, zero_apply] at ht
        have hht1 := congrArg Prod.fst ht
        have hht21 := congrArg (fun p ↦ p.2.1) ht
        have hht22 := congrArg (fun p ↦ p.2.2) ht
        rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · rw [fd.he_ι_1, hht1, hfst_eq]
        · exact (fd.he_ι_zero _ _).2.1.mpr hht21
        · exact (fd.he_ι_zero _ _).2.2.mpr hht22
    have hcomp' : mfderiv I_P 𝓘(ℝ, ℝ) ψ_φ r (fd.vecP (c₀, (0, 0)) r) =
        mfderiv I_P 𝓘(ℝ, ℝ) φ (r.1, (fd.o₁, fd.o₂))
          (fd.vecP (c₀, (0, 0)) (r.1, (fd.o₁, fd.o₂))) := by
      have hval := congrArg (fun L ↦ L (fd.vecP (c₀, (0, 0)) r)) hcomp
      change mfderiv I_P 𝓘(ℝ, ℝ) ψ_φ r (fd.vecP (c₀, (0, 0)) r) =
        mfderiv I_P 𝓘(ℝ, ℝ) φ (r.1, (fd.o₁, fd.o₂))
          (mfderiv 𝓘(ℝ, ↥T₀) I_P (fun q₀ : M₀ ↦ (q₀, (fd.o₁, fd.o₂))) r.1 fst_v) at hval
      rwa [hvec_eq] at hval
    have h_lhs : mvfderiv I_P ψ_φ r (fd.vecP (c₀, (0, 0)) r) =
        mfderiv I_P 𝓘(ℝ, ℝ) ψ_φ r (fd.vecP (c₀, (0, 0)) r) :=
      mvfderiv_apply_eq_mfderiv_apply ψ_φ r _
    have h_rhs : mvfderiv I_P φ (r.1, (fd.o₁, fd.o₂))
        (fd.vecP (c₀, (0, 0)) (r.1, (fd.o₁, fd.o₂))) =
        mfderiv I_P 𝓘(ℝ, ℝ) φ (r.1, (fd.o₁, fd.o₂))
          (fd.vecP (c₀, (0, 0)) (r.1, (fd.o₁, fd.o₂))) :=
      mvfderiv_apply_eq_mfderiv_apply φ (r.1, (fd.o₁, fd.o₂)) _
    rw [h_lhs, hcomp', ← h_rhs, hφ_d (r.1, (fd.o₁, fd.o₂)) c₀, hα_const c₀ r]
  have hg_has : HasMFDerivAt I_P 𝓘(ℝ, ℝ) g r (mvfderiv I_P g r) := (hg_md r).hasMFDerivAt
  have hψ_has : HasMFDerivAt I_P 𝓘(ℝ, ℝ) ψ_φ r (mvfderiv I_P ψ_φ r) :=
    (hψ_φ_sm.mdifferentiable (by simp) r).hasMFDerivAt
  have hq := congrArg (fun L ↦ L (fd.vecP (c₀, (0, 0)) r))
    (hg_has.div hψ_has (hφ_pos (r.1, (fd.o₁, fd.o₂))).ne').mfderiv
  change mfderiv I_P 𝓘(ℝ, ℝ) (g / ψ_φ) r (fd.vecP (c₀, (0, 0)) r) =
    (1 / ψ_φ r) * mvfderiv I_P g r (fd.vecP (c₀, (0, 0)) r) -
      (g r / ψ_φ r ^ 2) * mvfderiv I_P ψ_φ r (fd.vecP (c₀, (0, 0)) r) at hq
  rw [mvfderiv_apply_eq_mfderiv_apply (fun s ↦ g s / φ (s.1, (fd.o₁, fd.o₂))) r _]
  change mfderiv I_P 𝓘(ℝ, ℝ) (g / ψ_φ) r (fd.vecP (c₀, (0, 0)) r) = (0 : ℝ)
  rw [hq, hg_d r c₀, hψ_φ_deriv]
  have hne : ψ_φ r ≠ 0 := (hφ_pos (r.1, (fd.o₁, fd.o₂))).ne'
  field_simp [hne]; ring

private lemma splitting_warped_factor
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} [PreconnectedSpace M₀]
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦
      TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q)]
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (hiso : IsLocalRiemannianIsometry (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw)
    (hmpull : ∀ c,
      mpullback (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw (fd.vecM c) = fd.vecP c)
    (hvecM_D₀ : ∀ c₀ : ↥T₀, ∀ x ∈ Θ.source, fd.vecM (c₀, (0, 0)) x ∈ D₀ x)
    {V W : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (ws : WarpedFactorSetup fd V W)
    (hbase_emb : ∀ (c₀ d₀ : ↥T₀) (v : V) (q),
      mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun r ↦ inner ℝ (fd.vecP (c₀, (0, 0)) r) (fd.vecP (d₀, (0, 0)) r)) q
        (fd.vecP (ws.emb v) q) = 0)
    (hslice_oth : ∀ {g : M₀ × (M₁ × M₂) → ℝ},
      MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g →
      (∀ q (w : W), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
        (fd.vecP (ws.oth w) q) = 0) →
      ∀ q, g (fd.o₀, q.2) = g (ws.slice q))
    (hconst_vo : ∀ {g : M₀ × (M₁ × M₂) → ℝ},
      MDifferentiable (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) 𝓘(ℝ, ℝ) g →
      (∀ q (v : V), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
        (fd.vecP (ws.emb v) q) = 0) →
      (∀ q (w : W), mvfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) g q
        (fd.vecP (ws.oth w) q) = 0) →
      ∀ q, g q = g (q.1, (fd.o₁, fd.o₂))) :
    ∃ f : M₀ → ℝ, (∀ q₀, 0 < f q₀) ∧ ∀ q (v₁ v₂ : V),
      inner ℝ (fd.vecP (ws.emb v₁) q) (fd.vecP (ws.emb v₂) q) =
        f q.1 ^ 2 * inner ℝ (fd.vecP (ws.emb v₁) (ws.slice q))
          (fd.vecP (ws.emb v₂) (ws.slice q)) := by
  let P := M₀ × (M₁ × M₂)
  let I_P := 𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))
  have : IsManifold I_P 2 P := inferInstance
  have : IsContMDiffRiemannianBundle I_P 1 (↥T₀ × (↥T₁ × ↥T₂)) (fun q : P ↦ TangentSpace I_P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨hderiv_oth, hderiv_base, hH_D₀⟩ := warped_deriv_oth_base hiso hmpull hvecM_D₀ ws
  obtain ⟨hα_eq, hα_md, hα_oth, hα_emb⟩ :=
    warped_alpha_deriv_emb_oth fd hiso hmpull hvecM_D₀ ws hbase_emb hderiv_oth hderiv_base hH_D₀
  let φ : P → ℝ := fun q ↦ inner ℝ (fd.vecP (ws.emb ws.e_v) q) (fd.vecP (ws.emb ws.e_v) q)
  have hφ_sm : ContMDiff I_P 𝓘(ℝ, ℝ) ∞ φ :=
    ContMDiff.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
      (E := fun q : P ↦ TangentSpace I_P q) (b := id) (fd.hvecP_sm _) (fd.hvecP_sm _)
  have hφ_pos : ∀ q : P, 0 < φ q := fun q ↦ real_inner_self_pos.mpr (ws.he_ne q)
  let α : ↥T₀ → P → ℝ := fun c₀ q ↦ mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q
  have hφ_d : ∀ q c₀, mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) = φ q * α c₀ q := fun q c₀ ↦ by
    change _ = φ q * (mvfderiv I_P φ q (fd.vecP (c₀, (0, 0)) q) / φ q)
    field_simp [(hφ_pos q).ne']
  have hα_const : ∀ (c₀ : ↥T₀) (q : P), α c₀ q = α c₀ (q.1, (fd.o₁, fd.o₂)) :=
    fun c₀ q ↦ hconst_vo (hα_md c₀) (hα_emb c₀) (hα_oth c₀) q
  let f : M₀ → ℝ := fun q₀ ↦ Real.sqrt (φ (q₀, (fd.o₁, fd.o₂)) / φ (fd.o₀, (fd.o₁, fd.o₂)))
  refine ⟨f, fun _ ↦ Real.sqrt_pos.mpr (div_pos (hφ_pos _) (hφ_pos _)), fun q v₁ v₂ ↦ ?_⟩
  let g_vv : P → ℝ := fun r ↦ inner ℝ (fd.vecP (ws.emb v₁) r) (fd.vecP (ws.emb v₂) r)
  have hg_sm : ContMDiff I_P 𝓘(ℝ, ℝ) ∞ g_vv :=
    ContMDiff.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
      (E := fun q : P ↦ TangentSpace I_P q) (b := id) (fd.hvecP_sm _) (fd.hvecP_sm _)
  have hg_md : MDifferentiable I_P 𝓘(ℝ, ℝ) g_vv := hg_sm.mdifferentiable (by simp)
  have hι₀_sm : ContMDiff 𝓘(ℝ, ↥T₀) I_P ∞ (fun q₀ : M₀ ↦ (q₀, (fd.o₁, fd.o₂))) :=
    contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  have hψ_md : MDifferentiable I_P 𝓘(ℝ, ℝ) (fun r : P ↦ φ (r.1, (fd.o₁, fd.o₂))) :=
    (hφ_sm.comp (hι₀_sm.comp contMDiff_fst)).mdifferentiable (by simp)
  have hQ_md : MDifferentiable I_P 𝓘(ℝ, ℝ) (fun r ↦ g_vv r / φ (r.1, (fd.o₁, fd.o₂))) := fun r ↦
    ((hg_md r).hasMFDerivAt.div (hψ_md r).hasMFDerivAt (hφ_pos _).ne').mdifferentiableAt
  have hg_d : ∀ r c₀, mvfderiv I_P g_vv r (fd.vecP (c₀, (0, 0)) r) = g_vv r * α c₀ r := by
    intro r c₀
    change mvfderiv I_P _ r (fd.vecP (c₀, (0, 0)) r) =
      _ * (mvfderiv I_P _ r (fd.vecP (c₀, (0, 0)) r) / _)
    have hα_r : mvfderiv I_P (fun q ↦ inner ℝ (fd.vecP (ws.emb ws.e_v) q)
          (fd.vecP (ws.emb ws.e_v) q)) r (fd.vecP (c₀, (0, 0)) r) /
        inner ℝ (fd.vecP (ws.emb ws.e_v) r) (fd.vecP (ws.emb ws.e_v) r) =
        -2 * inner ℝ (ws.H_sph (fd.ψ_raw r)) (fd.vecM (c₀, (0, 0)) (fd.ψ_raw r)) := hα_eq c₀ r
    rw [hderiv_base v₁ v₂ c₀ r, hα_r]; ring
  have hQ_const := slice_const_base fd hQ_md
    (warped_quot_deriv_base fd hφ_sm hφ_pos hφ_d hα_const hg_md hg_d) q
  change g_vv q / φ (q.1, (fd.o₁, fd.o₂)) =
    g_vv (fd.o₀, q.2) / φ (fd.o₀, (fd.o₁, fd.o₂)) at hQ_const
  rw [hslice_oth hg_md (fun r w ↦ hderiv_oth v₁ v₂ w r) q] at hQ_const
  change g_vv q = f q.1 ^ 2 * g_vv (ws.slice q)
  rw [Real.sq_sqrt (div_nonneg (hφ_pos _).le (hφ_pos _).le)]
  have h1 := (div_eq_div_iff (hφ_pos (q.1, (fd.o₁, fd.o₂))).ne'
    (hφ_pos (fd.o₀, (fd.o₁, fd.o₂))).ne').mp hQ_const
  field_simp [(hφ_pos (fd.o₀, (fd.o₁, fd.o₂))).ne']; linarith

private lemma bilin_diag_split {W : Type*} [Add W] (B : W → W → ℝ)
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hadd_r : ∀ x y z, B x (y + z) = B x y + B x z)
    {v₀ v₁ v₂ w₀ w₁ w₂ : W}
    (h01 : B v₀ w₁ = 0) (h02 : B v₀ w₂ = 0) (h10 : B v₁ w₀ = 0)
    (h12 : B v₁ w₂ = 0) (h20 : B v₂ w₀ = 0) (h21 : B v₂ w₁ = 0) :
    B (v₀ + v₁ + v₂) (w₀ + w₁ + w₂) = B v₀ w₀ + B v₁ w₁ + B v₂ w₂ := by
  simp only [hadd_l, hadd_r, h01, h02, h10, h12, h20, h21]; ring

private lemma pullback_slice₀_inner
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (g_P : ContMDiffRiemannianMetric (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦
        TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q))
    (hι₀_sm : ContMDiff 𝓘(ℝ, ↥T₀) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (fun q₀ : M₀ ↦ (q₀, (fd.o₁, fd.o₂))))
    (hι₀_inj : ∀ q₀, Function.Injective
      (mfderiv 𝓘(ℝ, ↥T₀) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun x₀ ↦ (x₀, (fd.o₁, fd.o₂))) q₀))
    (q : M₀ × (M₁ × M₂))
    (v w : TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q) :
    (g_P.pullback _ hι₀_sm hι₀_inj).inner q.1 (tripleTangentEquiv q v).1
        (tripleTangentEquiv q w).1 =
      g_P.inner (q.1, (fd.o₁, fd.o₂))
        (fd.vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 (tripleTangentEquiv q v).1, (0, 0))
          (q.1, (fd.o₁, fd.o₂)))
        (fd.vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 (tripleTangentEquiv q w).1, (0, 0))
          (q.1, (fd.o₁, fd.o₂))) := by
  let I₀ := 𝓘(ℝ, ↥T₀); let I₁ := 𝓘(ℝ, ↥T₁); let I₂ := 𝓘(ℝ, ↥T₂)
  let I_P := I₀.prod (I₁.prod I₂)
  have hm0 : ∀ u : TangentSpace I_P q,
      mfderiv I₀ I_P (fun x₀ ↦ (x₀, (fd.o₁, fd.o₂))) q.1 (tripleTangentEquiv q u).1 =
        fd.vecP (tangentSpaceOpenEquiv (I := I₀) q.1 (tripleTangentEquiv q u).1, (0, 0))
          (q.1, (fd.o₁, fd.o₂)) := fun u ↦ (fd.e_ι _).injective <| by
    have hd := hasMFDerivAt_triple_prod_eq (hasMFDerivAt_id q.1)
      (hasMFDerivAt_const (I := I₀) (I' := I₁) fd.o₁ q.1)
      (hasMFDerivAt_const (I := I₀) (I' := I₂) fd.o₂ q.1) (tripleTangentEquiv q u).1
    dsimp only [id_eq] at hd
    simp only [ContinuousLinearMap.id_apply, zero_apply] at hd
    have h1 := congrArg Prod.fst hd
    have h21 := congrArg (fun p ↦ p.2.1) hd
    have h22 := congrArg (fun p ↦ p.2.2) hd
    rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (by rw [fd.he_ι_1, h1])
      (Prod.ext ((fd.he_ι_zero _ _).2.1.mpr h21) ((fd.he_ι_zero _ _).2.2.mpr h22))
  rw [g_P.pullback_inner _ hι₀_sm hι₀_inj q.1, hm0 v, hm0 w]

private lemma pullback_slice₁_inner
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (g_P : ContMDiffRiemannianMetric (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦
        TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q))
    (hι₁_sm : ContMDiff 𝓘(ℝ, ↥T₁) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (fun q₁ : M₁ ↦ (fd.o₀, (q₁, fd.o₂))))
    (hι₁_inj : ∀ q₁, Function.Injective
      (mfderiv 𝓘(ℝ, ↥T₁) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun x₁ ↦ (fd.o₀, (x₁, fd.o₂))) q₁))
    (q : M₀ × (M₁ × M₂))
    (v w : TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q) :
    (g_P.pullback _ hι₁_sm hι₁_inj).inner q.2.1 (tripleTangentEquiv q v).2.1
        (tripleTangentEquiv q w).2.1 =
      g_P.inner (fd.o₀, (q.2.1, fd.o₂))
        (fd.vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1 (tripleTangentEquiv q v).2.1, 0))
          (fd.o₀, (q.2.1, fd.o₂)))
        (fd.vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1 (tripleTangentEquiv q w).2.1, 0))
          (fd.o₀, (q.2.1, fd.o₂))) := by
  let I₀ := 𝓘(ℝ, ↥T₀); let I₁ := 𝓘(ℝ, ↥T₁); let I₂ := 𝓘(ℝ, ↥T₂)
  let I_P := I₀.prod (I₁.prod I₂)
  have hm1 : ∀ u : TangentSpace I_P q,
      mfderiv I₁ I_P (fun x₁ ↦ (fd.o₀, (x₁, fd.o₂))) q.2.1 (tripleTangentEquiv q u).2.1 =
        fd.vecP (0, (tangentSpaceOpenEquiv (I := I₁) q.2.1 (tripleTangentEquiv q u).2.1, 0))
          (fd.o₀, (q.2.1, fd.o₂)) := fun u ↦ (fd.e_ι _).injective <| by
    have hd := hasMFDerivAt_triple_prod_eq
      (hasMFDerivAt_const (I := I₁) (I' := I₀) fd.o₀ q.2.1)
      (hasMFDerivAt_id q.2.1)
      (hasMFDerivAt_const (I := I₁) (I' := I₂) fd.o₂ q.2.1) (tripleTangentEquiv q u).2.1
    dsimp only [id_eq] at hd
    simp only [ContinuousLinearMap.id_apply, zero_apply] at hd
    have h1 : (tripleTangentEquiv (fd.o₀, (q.2.1, fd.o₂))
        (mfderiv I₁ I_P (fun x₁ ↦ (fd.o₀, (x₁, fd.o₂))) q.2.1
          (tripleTangentEquiv q u).2.1)).1 = 0 := congrArg Prod.fst hd
    have h21 : (tripleTangentEquiv (fd.o₀, (q.2.1, fd.o₂))
        (mfderiv I₁ I_P (fun x₁ ↦ (fd.o₀, (x₁, fd.o₂))) q.2.1
          (tripleTangentEquiv q u).2.1)).2.1 =
        (tripleTangentEquiv q u).2.1 := congrArg (fun p ↦ p.2.1) hd
    have h22 : (tripleTangentEquiv (fd.o₀, (q.2.1, fd.o₂))
        (mfderiv I₁ I_P (fun x₁ ↦ (fd.o₀, (x₁, fd.o₂))) q.2.1
          (tripleTangentEquiv q u).2.1)).2.2 = 0 := congrArg (fun p ↦ p.2.2) hd
    rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext ((fd.he_ι_zero _ _).1.mpr h1)
      (Prod.ext (by rw [fd.he_ι_21, h21]) ((fd.he_ι_zero _ _).2.2.mpr h22))
  rw [g_P.pullback_inner _ hι₁_sm hι₁_inj q.2.1, hm1 v, hm1 w]

private lemma pullback_slice₂_inner
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (g_P : ContMDiffRiemannianMetric (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : M₀ × (M₁ × M₂) ↦
        TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q))
    (hι₂_sm : ContMDiff 𝓘(ℝ, ↥T₂) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) ∞
      (fun q₂ : M₂ ↦ (fd.o₀, (fd.o₁, q₂))))
    (hι₂_inj : ∀ q₂, Function.Injective
      (mfderiv 𝓘(ℝ, ↥T₂) (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂)))
        (fun x₂ ↦ (fd.o₀, (fd.o₁, x₂))) q₂))
    (q : M₀ × (M₁ × M₂))
    (v w : TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q) :
    (g_P.pullback _ hι₂_sm hι₂_inj).inner q.2.2 (tripleTangentEquiv q v).2.2
        (tripleTangentEquiv q w).2.2 =
      g_P.inner (fd.o₀, (fd.o₁, q.2.2))
        (fd.vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2
          (tripleTangentEquiv q v).2.2)) (fd.o₀, (fd.o₁, q.2.2)))
        (fd.vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2
          (tripleTangentEquiv q w).2.2)) (fd.o₀, (fd.o₁, q.2.2))) := by
  let I₀ := 𝓘(ℝ, ↥T₀); let I₁ := 𝓘(ℝ, ↥T₁); let I₂ := 𝓘(ℝ, ↥T₂)
  let I_P := I₀.prod (I₁.prod I₂)
  have hm2 : ∀ u : TangentSpace I_P q,
      mfderiv I₂ I_P (fun x₂ ↦ (fd.o₀, (fd.o₁, x₂))) q.2.2 (tripleTangentEquiv q u).2.2 =
        fd.vecP (0, (0, tangentSpaceOpenEquiv (I := I₂) q.2.2 (tripleTangentEquiv q u).2.2))
          (fd.o₀, (fd.o₁, q.2.2)) := fun u ↦ (fd.e_ι _).injective <| by
    have hd := hasMFDerivAt_triple_prod_eq
      (hasMFDerivAt_const (I := I₂) (I' := I₀) fd.o₀ q.2.2)
      (hasMFDerivAt_const (I := I₂) (I' := I₁) fd.o₁ q.2.2)
      (hasMFDerivAt_id q.2.2) (tripleTangentEquiv q u).2.2
    dsimp only [id_eq] at hd
    simp only [ContinuousLinearMap.id_apply, zero_apply] at hd
    have h1 : (tripleTangentEquiv (fd.o₀, (fd.o₁, q.2.2))
        (mfderiv I₂ I_P (fun x₂ ↦ (fd.o₀, (fd.o₁, x₂))) q.2.2
          (tripleTangentEquiv q u).2.2)).1 = 0 := congrArg Prod.fst hd
    have h21 : (tripleTangentEquiv (fd.o₀, (fd.o₁, q.2.2))
        (mfderiv I₂ I_P (fun x₂ ↦ (fd.o₀, (fd.o₁, x₂))) q.2.2
          (tripleTangentEquiv q u).2.2)).2.1 = 0 := congrArg (fun p ↦ p.2.1) hd
    have h22 : (tripleTangentEquiv (fd.o₀, (fd.o₁, q.2.2))
        (mfderiv I₂ I_P (fun x₂ ↦ (fd.o₀, (fd.o₁, x₂))) q.2.2
          (tripleTangentEquiv q u).2.2)).2.2 =
        (tripleTangentEquiv q u).2.2 := congrArg (fun p ↦ p.2.2) hd
    rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext ((fd.he_ι_zero _ _).1.mpr h1)
      (Prod.ext ((fd.he_ι_zero _ _).2.1.mpr h21) (by rw [fd.he_ι_22, h22]))
  rw [g_P.pullback_inner _ hι₂_sm hι₂_inj q.2.2, hm2 v, hm2 w]

private lemma vecP_triple_decomp
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂}
    (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (q : M₀ × (M₁ × M₂))
    (v : TangentSpace (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) q) :
    v =
      fd.vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₀)) q.1 (tripleTangentEquiv q v).1, (0, 0)) q +
        fd.vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) q.2.1
          (tripleTangentEquiv q v).2.1, 0)) q +
        fd.vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) q.2.2
          (tripleTangentEquiv q v).2.2)) q :=
  (fd.e_ι q).injective <| by
    rw [← fd.he_ι_1 q v, ← fd.he_ι_21 q v, ← fd.he_ι_22 q v,
      map_add, map_add, fd.hvecP_apply, fd.hvecP_apply, fd.hvecP_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

private lemma assemble_isBiwarpedProduct
    {T₀ T₁ T₂ : Type u}
    [NormedAddCommGroup T₀] [NormedSpace ℝ T₀]
    [NormedAddCommGroup T₁] [NormedSpace ℝ T₁]
    [NormedAddCommGroup T₂] [NormedSpace ℝ T₂]
    {M₀ : TopologicalSpace.Opens T₀} {M₁ : TopologicalSpace.Opens T₁}
    {M₂ : TopologicalSpace.Opens T₂}
    (o₀ : M₀) (o₁ : M₁) (o₂ : M₂)
    (vecP : T₀ × (T₁ × T₂) → Π q : M₀ × (M₁ × M₂),
      TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q)
    (hdecomp : ∀ (q : M₀ × (M₁ × M₂))
      (v : TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q),
      v =
        vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₀)) q.1 (tripleTangentEquiv q v).1, (0, 0)) q +
          vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₁)) q.2.1
            (tripleTangentEquiv q v).2.1, 0)) q +
          vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₂)) q.2.2
            (tripleTangentEquiv q v).2.2)) q)
    (B : ∀ q : M₀ × (M₁ × M₂),
      TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q →
        TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q → ℝ)
    (hB_symm : ∀ q x y, B q x y = B q y x)
    (hB_add_l : ∀ q x y z, B q (x + y) z = B q x z + B q y z)
    (hB_add_r : ∀ q x y z, B q x (y + z) = B q x y + B q x z)
    (f₁ f₂ : M₀ → ℝ)
    (horth01 : ∀ (c₀ : T₀) (c₁ : T₁) (q),
      B q (vecP (c₀, (0, 0)) q) (vecP (0, (c₁, 0)) q) = 0)
    (horth02 : ∀ (c₀ : T₀) (c₂ : T₂) (q),
      B q (vecP (c₀, (0, 0)) q) (vecP (0, (0, c₂)) q) = 0)
    (horth12 : ∀ (c₁ : T₁) (c₂ : T₂) (q),
      B q (vecP (0, (c₁, 0)) q) (vecP (0, (0, c₂)) q) = 0)
    (hbase_const : ∀ (c₀ d₀ : T₀) (q),
      B q (vecP (c₀, (0, 0)) q) (vecP (d₀, (0, 0)) q) =
        B (q.1, (o₁, o₂)) (vecP (c₀, (0, 0)) (q.1, (o₁, o₂)))
          (vecP (d₀, (0, 0)) (q.1, (o₁, o₂))))
    (hf₁_eq : ∀ (q) (c₁ d₁ : T₁),
      B q (vecP (0, (c₁, 0)) q) (vecP (0, (d₁, 0)) q) =
        f₁ q.1 ^ 2 * B (o₀, (q.2.1, o₂))
          (vecP (0, (c₁, 0)) (o₀, (q.2.1, o₂)))
          (vecP (0, (d₁, 0)) (o₀, (q.2.1, o₂))))
    (hf₂_eq : ∀ (q) (c₂ d₂ : T₂),
      B q (vecP (0, (0, c₂)) q) (vecP (0, (0, d₂)) q) =
        f₂ q.1 ^ 2 * B (o₀, (o₁, q.2.2))
          (vecP (0, (0, c₂)) (o₀, (o₁, q.2.2)))
          (vecP (0, (0, d₂)) (o₀, (o₁, q.2.2))))
    [RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace 𝓘(ℝ, T₀) x₀)]
    [RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace 𝓘(ℝ, T₁) x₁)]
    [RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace 𝓘(ℝ, T₂) x₂)]
    [RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦
      TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q)]
    (hin_P : ∀ (q : M₀ × (M₁ × M₂))
      (v w : TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q),
      inner ℝ v w = B q v w)
    (hin_0 : ∀ (q : M₀ × (M₁ × M₂))
      (v w : TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q),
      inner ℝ (tripleTangentEquiv q v).1 (tripleTangentEquiv q w).1 =
        B (q.1, (o₁, o₂))
          (vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₀)) q.1 (tripleTangentEquiv q v).1, (0, 0))
            (q.1, (o₁, o₂)))
          (vecP (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₀)) q.1 (tripleTangentEquiv q w).1, (0, 0))
            (q.1, (o₁, o₂))))
    (hin_1 : ∀ (q : M₀ × (M₁ × M₂))
      (v w : TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q),
      inner ℝ (tripleTangentEquiv q v).2.1 (tripleTangentEquiv q w).2.1 =
        B (o₀, (q.2.1, o₂))
          (vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₁)) q.2.1
            (tripleTangentEquiv q v).2.1, 0)) (o₀, (q.2.1, o₂)))
          (vecP (0, (tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₁)) q.2.1
            (tripleTangentEquiv q w).2.1, 0)) (o₀, (q.2.1, o₂))))
    (hin_2 : ∀ (q : M₀ × (M₁ × M₂))
      (v w : TangentSpace (𝓘(ℝ, T₀).prod (𝓘(ℝ, T₁).prod 𝓘(ℝ, T₂))) q),
      inner ℝ (tripleTangentEquiv q v).2.2 (tripleTangentEquiv q w).2.2 =
        B (o₀, (o₁, q.2.2))
          (vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₂)) q.2.2
            (tripleTangentEquiv q v).2.2)) (o₀, (o₁, q.2.2)))
          (vecP (0, (0, tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₂)) q.2.2
            (tripleTangentEquiv q w).2.2)) (o₀, (o₁, q.2.2)))) :
    IsBiwarpedProduct 𝓘(ℝ, T₀) 𝓘(ℝ, T₁) 𝓘(ℝ, T₂) M₀ M₁ M₂ f₁ f₂ := by
  refine ⟨fun q v w ↦ ?_⟩
  let c₀ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₀)) q.1 (tripleTangentEquiv q v).1
  let c₁ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₁)) q.2.1 (tripleTangentEquiv q v).2.1
  let c₂ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₂)) q.2.2 (tripleTangentEquiv q v).2.2
  let d₀ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₀)) q.1 (tripleTangentEquiv q w).1
  let d₁ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₁)) q.2.1 (tripleTangentEquiv q w).2.1
  let d₂ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, T₂)) q.2.2 (tripleTangentEquiv q w).2.2
  let v₀ := vecP (c₀, (0, 0)) q; let v₁ := vecP (0, (c₁, 0)) q
  let v₂ := vecP (0, (0, c₂)) q
  let w₀ := vecP (d₀, (0, 0)) q; let w₁ := vecP (0, (d₁, 0)) q
  let w₂ := vecP (0, (0, d₂)) q
  have hv_eq : v = v₀ + v₁ + v₂ := hdecomp q v
  have hw_eq : w = w₀ + w₁ + w₂ := hdecomp q w
  have h10 : B q v₁ w₀ = 0 := (hB_symm q v₁ w₀).trans (horth01 d₀ c₁ q)
  have h20 : B q v₂ w₀ = 0 := (hB_symm q v₂ w₀).trans (horth02 d₀ c₂ q)
  have h21 : B q v₂ w₁ = 0 := (hB_symm q v₂ w₁).trans (horth12 d₁ c₂ q)
  have hsplit : B q v w = B q v₀ w₀ + B q v₁ w₁ + B q v₂ w₂ := by
    rw [hv_eq, hw_eq]
    exact bilin_diag_split (B q) (hB_add_l q) (hB_add_r q)
      (horth01 c₀ d₁ q) (horth02 c₀ d₂ q) h10 (horth12 c₁ d₂ q) h20 h21
  rw [hin_P q v w, hin_0 q v w, hin_1 q v w, hin_2 q v w, hsplit,
    hbase_const c₀ d₀ q, hf₁_eq q c₁ d₁, hf₂_eq q c₂ d₂]

private lemma nonempty_dist_vecP_fib₁
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ D₁ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (hmap_D₁ : ∀ q, Submodule.map
      (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw q).toLinearMap
      (fiber₁Distribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁)) (I₂ := 𝓘(ℝ, ↥T₂)) q) =
      D₁ (fd.ψ_raw q))
    (hD₁_ne : ∀ x, D₁ x ≠ ⊥) : ∃ e₁ : ↥T₁, ∀ q, fd.vecP (0, (e₁, 0)) q ≠ 0 := by
  obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ D₁ (fd.ψ_raw (fd.o₀, (fd.o₁, fd.o₂))), u ≠ 0 := by
    by_contra! hall
    exact hD₁_ne _ (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℝ).mpr (hall v hv))
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Submodule.mem_map.mp ((hmap_D₁ _).symm ▸ hu_mem)
  let e₁ : ↥T₁ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) fd.o₁
    (tripleTangentEquiv (fd.o₀, (fd.o₁, fd.o₂)) v₀).2.1
  have he₁_0 : e₁ ≠ 0 := fun he0 ↦ hu_ne <| hv₀_eq.symm.trans <| by
    have hv_21 : (tripleTangentEquiv (fd.o₀, (fd.o₁, fd.o₂)) v₀).2.1 = 0 :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₁)) fd.o₁).injective (he0.trans (map_zero _).symm)
    have hv0 : v₀ = 0 := (tripleTangentEquiv _).injective <| by
      rw [map_zero]; exact Prod.ext hv₀_mem.1 (Prod.ext hv_21 hv₀_mem.2)
    rw [hv0, map_zero]
  exact ⟨e₁, fun q h0 ↦ he₁_0 <| by
    have h2 := congrArg (fun u ↦ (fd.e_ι q u).2.1) h0
    rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2; exact h2⟩

private lemma nonempty_dist_vecP_fib₂
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D₀ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)} {T₀ T₁ T₂ : Submodule ℝ E}
    {Θ : PartialDiffeomorph I 𝓘(ℝ, ↥T₀ × (↥T₁ × ↥T₂)) M (↥T₀ × (↥T₁ × ↥T₂)) ∞}
    {M₀ : TopologicalSpace.Opens ↥T₀} {M₁ : TopologicalSpace.Opens ↥T₁}
    {M₂ : TopologicalSpace.Opens ↥T₂} (fd : PullbackFrameData I D₀ T₀ T₁ T₂ Θ M₀ M₁ M₂)
    (hmap_D₂ : ∀ q, Submodule.map
      (mfderiv (𝓘(ℝ, ↥T₀).prod (𝓘(ℝ, ↥T₁).prod 𝓘(ℝ, ↥T₂))) I fd.ψ_raw q).toLinearMap
      (fiber₂Distribution (I₀ := 𝓘(ℝ, ↥T₀)) (I₁ := 𝓘(ℝ, ↥T₁)) (I₂ := 𝓘(ℝ, ↥T₂)) q) =
      D₂ (fd.ψ_raw q))
    (hD₂_ne : ∀ x, D₂ x ≠ ⊥) : ∃ e₂ : ↥T₂, ∀ q, fd.vecP (0, (0, e₂)) q ≠ 0 := by
  obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ D₂ (fd.ψ_raw (fd.o₀, (fd.o₁, fd.o₂))), u ≠ 0 := by
    by_contra! hall
    exact hD₂_ne _ (eq_bot_iff.mpr fun v hv ↦ (Submodule.mem_bot ℝ).mpr (hall v hv))
  obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Submodule.mem_map.mp ((hmap_D₂ _).symm ▸ hu_mem)
  let e₂ : ↥T₂ := tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) fd.o₂
    (tripleTangentEquiv (fd.o₀, (fd.o₁, fd.o₂)) v₀).2.2
  have he₂_0 : e₂ ≠ 0 := fun he0 ↦ hu_ne <| hv₀_eq.symm.trans <| by
    have hv_22 : (tripleTangentEquiv (fd.o₀, (fd.o₁, fd.o₂)) v₀).2.2 = 0 :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ↥T₂)) fd.o₂).injective (he0.trans (map_zero _).symm)
    have hv0 : v₀ = 0 := (tripleTangentEquiv _).injective <| by
      rw [map_zero]; exact Prod.ext hv₀_mem.1 (Prod.ext hv₀_mem.2 hv_22)
    rw [hv0, map_zero]
  exact ⟨e₂, fun q h0 ↦ he₂_0 <| by
    have h2 := congrArg (fun u ↦ (fd.e_ι q u).2.2) h0
    rw [fd.hvecP_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2; exact h2⟩

/-- **Remark 5.1** (Dillen–Nölker 1993, *J. Reine Angew. Math.* 435, Remark 2.1):
If the tangent bundle of a Riemannian manifold `M` splits into an orthogonal sum
`TM = 𝒟₀ ⊕ 𝒟₁ ⊕ 𝒟₂` of nontrivial smooth distributions such that `𝒟₁` and `𝒟₂` are spherical
and their orthogonal complements `𝒟₀ ⊕ 𝒟₂` and `𝒟₀ ⊕ 𝒟₁` are autoparallel, then around every
point `p₀ ∈ M` there exists an open neighborhood isometric to a biwarped product
`M₀ ×_{f₁} M₁ ×_{f₂} M₂` matching `𝒟₀, 𝒟₁, 𝒟₂`. -/
theorem dillenNolker_local_biwarped_splitting
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
    (D₀ D₁ D₂ : Π x : M, Submodule ℝ (TangentSpace I x)) (H₁ H₂ : Π x : M, TangentSpace I x)
    (_hD₀_ne : ∀ x, D₀ x ≠ ⊥) (hD₁_ne : ∀ x, D₁ x ≠ ⊥) (hD₂_ne : ∀ x, D₂ x ≠ ⊥)
    (h01 : ∀ x u v, u ∈ D₀ x → v ∈ D₁ x → inner ℝ u v = 0)
    (h02 : ∀ x u v, u ∈ D₀ x → v ∈ D₂ x → inner ℝ u v = 0)
    (h12 : ∀ x u v, u ∈ D₁ x → v ∈ D₂ x → inner ℝ u v = 0) (htop : ∀ x, D₀ x ⊔ D₁ x ⊔ D₂ x = ⊤)
    (hD₀_reg : ∃ k₀, IsContMDiffDistribution I ∞ k₀ D₀)
    (hD₁_reg : ∃ k₁, IsContMDiffDistribution I ∞ k₁ D₁)
    (hD₂_reg : ∃ k₂, IsContMDiffDistribution I ∞ k₂ D₂)
    (hSph₁ : IsSphericalDist I D₁ H₁) (hSph₂ : IsSphericalDist I D₂ H₂)
    (hAuto₁ : IsAutoparallel I (fun x ↦ D₀ x ⊔ D₂ x))
    (hAuto₂ : IsAutoparallel I (fun x ↦ D₀ x ⊔ D₁ x)) (p₀ : M) :
    ∃ (U : TopologicalSpace.Opens M) (_ : p₀ ∈ U) (E₀ E₁ E₂ : Type u)
      (_ : NormedAddCommGroup E₀) (_ : NormedSpace ℝ E₀) (_ : FiniteDimensional ℝ E₀)
      (_ : NormedAddCommGroup E₁) (_ : NormedSpace ℝ E₁) (_ : FiniteDimensional ℝ E₁)
      (_ : NormedAddCommGroup E₂) (_ : NormedSpace ℝ E₂) (_ : FiniteDimensional ℝ E₂)
      (H₀ H₁' H₂' : Type u) (_ : TopologicalSpace H₀) (_ : TopologicalSpace H₁')
      (_ : TopologicalSpace H₂') (I₀ : ModelWithCorners ℝ E₀ H₀) (I₁ : ModelWithCorners ℝ E₁ H₁')
      (I₂ : ModelWithCorners ℝ E₂ H₂')
      (M₀ : Type u) (_ : TopologicalSpace M₀) (_ : ChartedSpace H₀ M₀) (_ : IsManifold I₀ ∞ M₀)
      (M₁ : Type u) (_ : TopologicalSpace M₁) (_ : ChartedSpace H₁' M₁) (_ : IsManifold I₁ ∞ M₁)
      (M₂ : Type u) (_ : TopologicalSpace M₂) (_ : ChartedSpace H₂' M₂) (_ : IsManifold I₂ ∞ M₂)
      (_ : RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀))
      (_ : RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁))
      (_ : RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂))
      (_ : RiemannianBundle (fun q : M₀ × (M₁ × M₂) ↦ TangentSpace (I₀.prod (I₁.prod I₂)) q))
      (f₁ f₂ : M₀ → ℝ), (∀ x₀, 0 < f₁ x₀) ∧ (∀ x₀, 0 < f₂ x₀) ∧
      IsBiwarpedProduct I₀ I₁ I₂ M₀ M₁ M₂ f₁ f₂ ∧
      ∃ (ψ : M₀ × (M₁ × M₂) → U), Function.Bijective ψ ∧
        IsIsometricImmersion (I₀.prod (I₁.prod I₂)) I 2 (fun q ↦ (ψ q : M)) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I (fun r ↦ (ψ r : M)) q).toLinearMap
          (baseDistribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = D₀ (ψ q : M)) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I (fun r ↦ (ψ r : M)) q).toLinearMap
          (fiber₁Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = D₁ (ψ q : M)) ∧
        (∀ q, Submodule.map (mfderiv (I₀.prod (I₁.prod I₂)) I (fun r ↦ (ψ r : M)) q).toLinearMap
          (fiber₂Distribution (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) q) = D₂ (ψ q : M)) := by
  obtain ⟨k₀, hD₀⟩ := hD₀_reg; obtain ⟨k₁, hD₁⟩ := hD₁_reg; obtain ⟨k₂, hD₂⟩ := hD₂_reg
  have hK₀_inv := isInvolutiveDistribution_sup_spherical
    h01 h02 h12 htop hD₀ hD₁ hD₂ hSph₁ hSph₂ hAuto₁ hAuto₂
  obtain ⟨T₀, T₁, T₂, r, hr, Θ, hp₀Θ, hΘ_target, hΘ_D₀, hΘ_D₁, hΘ_D₂⟩ :=
    exists_frobenius_ball_chart h01 h02 h12 htop hD₀ hD₁ hD₂
      hK₀_inv hAuto₁.isInvolutiveDistribution hAuto₂.isInvolutiveDistribution p₀
  let M₀ : TopologicalSpace.Opens ↥T₀ := ⟨Metric.ball (0 : ↥T₀) r, Metric.isOpen_ball⟩
  let M₁ : TopologicalSpace.Opens ↥T₁ := ⟨Metric.ball (0 : ↥T₁) r, Metric.isOpen_ball⟩
  let M₂ : TopologicalSpace.Opens ↥T₂ := ⟨Metric.ball (0 : ↥T₂) r, Metric.isOpen_ball⟩
  let I₀ := 𝓘(ℝ, ↥T₀); let I₁ := 𝓘(ℝ, ↥T₁); let I₂ := 𝓘(ℝ, ↥T₂)
  let P := M₀ × (M₁ × M₂); let I_P := I₀.prod (I₁.prod I₂)
  have : PreconnectedSpace M₀ :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ↥T₀) r).isPreconnected
  have : PreconnectedSpace M₁ :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ↥T₁) r).isPreconnected
  have : PreconnectedSpace M₂ :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ↥T₂) r).isPreconnected
  obtain ⟨fd, hmap_D₁, hmap_D₂, hvecM_D₀, hvecM_D₁, hvecM_D₂⟩ :=
    mk_pullback_frame_data hr Θ hΘ_target hΘ_D₀ hΘ_D₁ hΘ_D₂
  let g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
  let g_P : ContMDiffRiemannianMetric I_P ∞ (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : P ↦ TangentSpace I_P q) :=
    g_M.pullback fd.ψ_raw fd.hψ_sm (fun q ↦ (fd.hψ_inv q).bijective.1)
  let rb_P : RiemannianBundle (fun q : P ↦ TangentSpace I_P q) := ⟨g_P.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I_P ∞ (↥T₀ × (↥T₁ × ↥T₂))
      (fun q : P ↦ TangentSpace I_P q) :=
    ⟨g_P.inner, g_P.contMDiff, fun _ _ _ ↦ rfl⟩
  have hiso : IsLocalRiemannianIsometry I_P I fd.ψ_raw := ⟨fd.hψ_sm, fd.hψ_inv, fun q v w ↦ by
    change inner ℝ (mfderiv I_P I fd.ψ_raw q v) (mfderiv I_P I fd.ψ_raw q w) =
      (g_M.pullback fd.ψ_raw fd.hψ_sm _).inner q v w
    rw [g_M.pullback_inner fd.ψ_raw fd.hψ_sm _ q v w,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl⟩
  have hψ_imm : IsIsometricImmersion I_P I 2 fd.ψ_raw :=
    hiso.isIsometricImmersion.of_le (by norm_num)
  let ι₀ : M₀ → P := fun q₀ ↦ (q₀, (fd.o₁, fd.o₂))
  let ι₁ : M₁ → P := fun q₁ ↦ (fd.o₀, (q₁, fd.o₂))
  let ι₂ : M₂ → P := fun q₂ ↦ (fd.o₀, (fd.o₁, q₂))
  have hι₀_sm : ContMDiff I₀ I_P ∞ ι₀ :=
    contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  have hι₁_sm : ContMDiff I₁ I_P ∞ ι₁ :=
    contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
  have hι₂_sm : ContMDiff I₂ I_P ∞ ι₂ :=
    contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  have hι₀_inj : ∀ q₀, Function.Injective (mfderiv I₀ I_P ι₀ q₀) := fun q₀ u v h ↦ by
    have hd := fun w ↦ hasMFDerivAt_triple_prod_eq (hasMFDerivAt_id q₀)
      (hasMFDerivAt_const (I := I₀) (I' := I₁) fd.o₁ q₀)
      (hasMFDerivAt_const (I := I₀) (I' := I₂) fd.o₂ q₀) w
    have h1 := congrArg (fun w ↦ (tripleTangentEquiv (ι₀ q₀) w).1) h
    exact (congrArg Prod.fst (hd u)).symm.trans (h1.trans (congrArg Prod.fst (hd v)))
  have hι₁_inj : ∀ q₁, Function.Injective (mfderiv I₁ I_P ι₁ q₁) := fun q₁ u v h ↦ by
    have hd := fun w ↦ hasMFDerivAt_triple_prod_eq
      (hasMFDerivAt_const (I := I₁) (I' := I₀) fd.o₀ q₁)
      (hasMFDerivAt_id q₁) (hasMFDerivAt_const (I := I₁) (I' := I₂) fd.o₂ q₁) w
    have h1 := congrArg (fun w ↦ (tripleTangentEquiv (ι₁ q₁) w).2.1) h
    exact (congrArg (fun x ↦ x.2.1) (hd u)).symm.trans
      (h1.trans (congrArg (fun x ↦ x.2.1) (hd v)))
  have hι₂_inj : ∀ q₂, Function.Injective (mfderiv I₂ I_P ι₂ q₂) := fun q₂ u v h ↦ by
    have hd := fun w ↦ hasMFDerivAt_triple_prod_eq
      (hasMFDerivAt_const (I := I₂) (I' := I₀) fd.o₀ q₂)
      (hasMFDerivAt_const (I := I₂) (I' := I₁) fd.o₁ q₂) (hasMFDerivAt_id q₂) w
    have h1 := congrArg (fun w ↦ (tripleTangentEquiv (ι₂ q₂) w).2.2) h
    exact (congrArg (fun x ↦ x.2.2) (hd u)).symm.trans
      (h1.trans (congrArg (fun x ↦ x.2.2) (hd v)))
  let rb₀ : RiemannianBundle (fun x₀ : M₀ ↦ TangentSpace I₀ x₀) :=
    ⟨(g_P.pullback ι₀ hι₀_sm hι₀_inj).toRiemannianMetric⟩
  let rb₁ : RiemannianBundle (fun x₁ : M₁ ↦ TangentSpace I₁ x₁) :=
    ⟨(g_P.pullback ι₁ hι₁_sm hι₁_inj).toRiemannianMetric⟩
  let rb₂ : RiemannianBundle (fun x₂ : M₂ ↦ TangentSpace I₂ x₂) :=
    ⟨(g_P.pullback ι₂ hι₂_sm hι₂_inj).toRiemannianMetric⟩
  have hmpull : ∀ c, mpullback I_P I fd.ψ_raw (fd.vecM c) = fd.vecP c := fun c ↦
    funext fun q ↦ (hiso.mpullback_apply_eq_iff (fd.vecM c) (fd.vecP c q)).2
      (fd.hmfderiv_vecP c q).symm
  have horth_P_01 : ∀ (c₀ : ↥T₀) (c₁ : ↥T₁) (q : P),
      inner ℝ (fd.vecP (c₀, (0, 0)) q) (fd.vecP (0, (c₁, 0)) q) = 0 := fun c₀ c₁ q ↦ by
    rw [← hiso.inner_mfderiv q, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact h01 _ _ _ (hvecM_D₀ c₀ _ (fd.hψ_mem q)) (hvecM_D₁ c₁ _ (fd.hψ_mem q))
  have horth_P_02 : ∀ (c₀ : ↥T₀) (c₂ : ↥T₂) (q : P),
      inner ℝ (fd.vecP (c₀, (0, 0)) q) (fd.vecP (0, (0, c₂)) q) = 0 := fun c₀ c₂ q ↦ by
    rw [← hiso.inner_mfderiv q, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact h02 _ _ _ (hvecM_D₀ c₀ _ (fd.hψ_mem q)) (hvecM_D₂ c₂ _ (fd.hψ_mem q))
  have horth_P_12 : ∀ (c₁ : ↥T₁) (c₂ : ↥T₂) (q : P),
      inner ℝ (fd.vecP (0, (c₁, 0)) q) (fd.vecP (0, (0, c₂)) q) = 0 := fun c₁ c₂ q ↦ by
    rw [← hiso.inner_mfderiv q, fd.hmfderiv_vecP, fd.hmfderiv_vecP]
    exact h12 _ _ _ (hvecM_D₁ c₁ _ (fd.hψ_mem q)) (hvecM_D₂ c₂ _ (fd.hψ_mem q))
  have hbase_deriv₁ := slice_const_fib₂_of_vanish_fib₁ fd hiso hmpull hvecM_D₀
    (fun c₁ : ↥T₁ ↦ (0, (c₁, 0))) hvecM_D₁ h01
    (fun x u v hu hv ↦ by rw [real_inner_comm v u]; exact h12 x v u hv hu) hAuto₁
  have hbase_deriv₂ := slice_const_fib₂_of_vanish_fib₁ fd hiso hmpull hvecM_D₀
    (fun c₂ : ↥T₂ ↦ (0, (0, c₂))) hvecM_D₂ h02 h12 hAuto₂
  have hbase_const : ∀ (c₀ d₀ : ↥T₀) (q : P),
      inner ℝ (fd.vecP (c₀, (0, 0)) q) (fd.vecP (d₀, (0, 0)) q) =
        inner ℝ (fd.vecP (c₀, (0, 0)) (q.1, (fd.o₁, fd.o₂)))
          (fd.vecP (d₀, (0, 0)) (q.1, (fd.o₁, fd.o₂))) := fun c₀ d₀ q ↦
    (slice_const_fib₂ fd ((ContMDiff.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
      (E := fun q : P ↦ TangentSpace I_P q) (b := id)
      (fd.hvecP_sm _) (fd.hvecP_sm _)).mdifferentiable (by simp))
      (fun r c₂ ↦ hbase_deriv₂ c₀ d₀ c₂ r) q).trans
      (slice_const_fib₁ fd ((ContMDiff.inner_bundle (IB := I_P) (F := ↥T₀ × (↥T₁ × ↥T₂))
        (E := fun q : P ↦ TangentSpace I_P q) (b := id)
        (fd.hvecP_sm _) (fd.hvecP_sm _)).mdifferentiable (by simp))
        (fun r c₁ ↦ hbase_deriv₁ c₀ d₀ c₁ r) (q.1, (q.2.1, fd.o₂)))
  obtain ⟨e₁, he₁_ne⟩ := nonempty_dist_vecP_fib₁ fd hmap_D₁ hD₁_ne
  obtain ⟨e₂, he₂_ne⟩ := nonempty_dist_vecP_fib₂ fd hmap_D₂ hD₂_ne
  let ws₁ : WarpedFactorSetup fd ↥T₁ ↥T₂ :=
    ⟨fun v₁ ↦ (0, (v₁, 0)), fun v₂ ↦ (0, (0, v₂)), fun q ↦ (fd.o₀, (q.2.1, fd.o₂)),
      D₁, D₂, H₁, e₁, he₁_ne, hvecM_D₁, hvecM_D₂, h01, h02, h12, htop, hSph₁, hAuto₂⟩
  let ws₂ : WarpedFactorSetup fd ↥T₂ ↥T₁ :=
    ⟨fun v₂ ↦ (0, (0, v₂)), fun v₁ ↦ (0, (v₁, 0)), fun q ↦ (fd.o₀, (fd.o₁, q.2.2)),
      D₂, D₁, H₂, e₂, he₂_ne, hvecM_D₂, hvecM_D₁, h02, h01,
      fun x u v hu hv ↦ by rw [real_inner_comm v u]; exact h12 x v u hv hu,
      fun x ↦ by rw [sup_assoc, sup_comm (D₂ x) (D₁ x), ← sup_assoc]; exact htop x,
      hSph₂, hAuto₁⟩
  obtain ⟨f₁, hf₁_pos, hf₁_eq⟩ := splitting_warped_factor fd hiso hmpull hvecM_D₀ ws₁
    hbase_deriv₁ (fun hg h0 q ↦ slice_const_fib₂ fd hg h0 (fd.o₀, q.2))
    (fun hg h1 h2 q ↦ (slice_const_fib₂ fd hg h2 q).trans (slice_const_fib₁ fd hg h1 _))
  obtain ⟨f₂, hf₂_pos, hf₂_eq⟩ := splitting_warped_factor fd hiso hmpull hvecM_D₀ ws₂
    hbase_deriv₂ (fun hg h0 q ↦ slice_const_fib₁ fd hg h0 (fd.o₀, q.2))
    (fun hg h2 h1 q ↦ (slice_const_fib₂ fd hg h2 q).trans (slice_const_fib₁ fd hg h1 _))
  let _ := rb₀; let _ := rb₁; let _ := rb₂
  have hbw := assemble_isBiwarpedProduct fd.o₀ fd.o₁ fd.o₂ fd.vecP (vecP_triple_decomp fd)
    (fun q x y ↦ g_P.inner q x y) g_P.symm
    (fun q x y z ↦ by simp only [map_add, add_apply])
    (fun q x y z ↦ by simp only [map_add]) f₁ f₂
    (fun c₀ c₁ q ↦ horth_P_01 c₀ c₁ q) (fun c₀ c₂ q ↦ horth_P_02 c₀ c₂ q)
    (fun c₁ c₂ q ↦ horth_P_12 c₁ c₂ q) (fun c₀ d₀ q ↦ hbase_const c₀ d₀ q)
    (fun q c₁ d₁ ↦ hf₁_eq q c₁ d₁) (fun q c₂ d₂ ↦ hf₂_eq q c₂ d₂)
    (fun q v w ↦ rfl)
    (fun q v w ↦ pullback_slice₀_inner fd g_P hι₀_sm hι₀_inj q v w)
    (fun q v w ↦ pullback_slice₁_inner fd g_P hι₁_sm hι₁_inj q v w)
    (fun q v w ↦ pullback_slice₂_inner fd g_P hι₂_sm hι₂_inj q v w)
  exact ⟨⟨Θ.source, Θ.open_source⟩, hp₀Θ, ↥T₀, ↥T₁, ↥T₂, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ↥T₀, ↥T₁, ↥T₂, inferInstance, inferInstance, inferInstance, I₀, I₁, I₂,
    M₀, inferInstance, inferInstance, inferInstance, M₁, inferInstance, inferInstance,
    inferInstance, M₂, inferInstance, inferInstance, inferInstance, rb₀, rb₁, rb₂, rb_P,
    f₁, f₂, hf₁_pos, hf₂_pos, hbw, fun q ↦ ⟨fd.ψ_raw q, fd.hψ_mem q⟩, fd.hψ_bij, hψ_imm,
    fd.hmap_D₀, hmap_D₁, hmap_D₂⟩

end BiwarpedSplittingProof

end Papers.arxiv_1611_08469

end
