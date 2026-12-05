module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Pinned algebraic
   distances determined by Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.03172v2,
   https://arxiv.org/abs/1610.03172v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Order.Atoms

/-!
# Affine Planes in $F^3$ and Rudnev's Point-Plane Incidence Theorem

This module formalizes Section 2 (Theorem 2.1) of Giorgis Petridis, *Pinned algebraic
distances determined by Cartesian products in $\mathbb{F}_p^2$* (`arXiv:1610.03172v2`,
`Cart_Dist.tex`):

- `Papers.arxiv_1610_03172.affineSubspaceIncidences`: the number of ordered pairs
  $(u, \pi) \in P \times S$ with $u \in \pi$ for a finite point set $P$ and a finite family $S$ of
  affine subspaces.
- `Papers.arxiv_1610_03172.IsAffineHyperplane`, `Papers.arxiv_1610_03172.tripleDot`, and
  `Papers.arxiv_1610_03172.dotPlane`: the affine plane $\{ x \in F^3 : x \cdot \nu = c \}$ as a
  genuine `AffineSubspace F (F × F × F)` satisfying `IsAffineHyperplane` whenever $\nu \neq 0$,
  together with the canonical projective bridge to `Projectivization.hyperplaneIncidences` in
  $\mathbb{P}^3(F)$.
- `Papers.arxiv_1610_03172.exists_const_rudnev_point_plane_charP` and
  `Papers.arxiv_1610_03172.exists_const_rudnev_point_plane_zmod` (Theorem 2.1): for
  every $C_0 \ge 0$, there exists $C > 0$ such that for every odd prime $p$, finite point set
  $P \subseteq \mathbb{F}_p^3$, and finite family $S$ of affine planes in $\mathbb{F}_p^3$
  satisfying $|P| = |S| \le C_0 p^2$, the number of point-plane incidences satisfies
  $I(P, S) \le C (|P|^{3/2} + k |P|)$, where $k = \mathrm{affineMaxCollinear}\, P$.

## Main declarations

- `Papers.arxiv_1610_03172.affineSubspaceIncidences`: affine point-subspace incidence count.
- `Papers.arxiv_1610_03172.IsAffineHyperplane`, `Papers.arxiv_1610_03172.tripleDot`,
  `Papers.arxiv_1610_03172.dotPlane`, `Papers.arxiv_1610_03172.isHyperplane_dotPlane`,
  `Papers.arxiv_1610_03172.dotPlane_unit_last_eq_iff`: affine hyperplanes and dot-product affine
  planes in $F^3$.
- `Papers.arxiv_1610_03172.affineSubspaceIncidences_eq_hyperplaneIncidences`:
  exact bridge between affine point-plane incidences in $F^3$ and projective incidences in
  $\mathbb{P}^3(F)$.
- `Papers.arxiv_1610_03172.exists_const_rudnev_point_plane_charP`,
  `Papers.arxiv_1610_03172.exists_const_rudnev_point_plane_zmod`: Rudnev's point-plane
  incidence theorem over positive-characteristic fields and $\mathbb{F}_p^3$, proved under standard
  Lean axioms from `PaperLib.Combinatorics.PointPlaneIncidence.AffineIncidence`.

## Source correspondence

- `Cart_Dist.tex` (`arXiv:1610.03172v2`):
  - Section 2, Theorem 2.1 (lines 154–157): `IsAffineHyperplane`,
    `affineSubspaceIncidences`, `dotPlane`,
    `exists_const_rudnev_point_plane_charP`, `exists_const_rudnev_point_plane_zmod`.
-/

@[expose] public section

namespace Papers.arxiv_1610_03172

open Finset
open scoped LinearAlgebra.Projectivization

/-! ### 1. Point–subspace incidences and dot-product affine planes in $F^3$ -/

section AffinePlanes

/-- The number of point–subspace incidences $|\{ (u, \pi) \in P \times S : u \in \pi \}|$ between
a finite point set $P$ and a finite family $S$ of affine subspaces over a ring $k$. -/
noncomputable def affineSubspaceIncidences {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] (P : Finset E) (S : Finset (AffineSubspace k E)) : ℕ :=
  {x : E × AffineSubspace k E | x.1 ∈ P ∧ x.2 ∈ S ∧ x.1 ∈ x.2}.ncard

theorem affineSubspaceIncidences_def {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] (P : Finset E) (S : Finset (AffineSubspace k E)) :
    affineSubspaceIncidences P S =
      {x : E × AffineSubspace k E | x.1 ∈ P ∧ x.2 ∈ S ∧ x.1 ∈ x.2}.ncard := rfl

/-- Under decidability of point-subspace membership, `affineSubspaceIncidences P S` equals the
cardinality of the filtered Cartesian product `(P ×ˢ S).filter (fun x ↦ x.1 ∈ x.2)`. -/
theorem affineSubspaceIncidences_eq_card_filter {k V E : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V E] (P : Finset E) (S : Finset (AffineSubspace k E))
    [DecidablePred fun x : E × AffineSubspace k E ↦ x.1 ∈ x.2] :
    affineSubspaceIncidences P S = #((P ×ˢ S).filter fun x ↦ x.1 ∈ x.2) := by
  rw [affineSubspaceIncidences_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨p, π⟩
  simp [and_assoc]

@[simp, grind =]
theorem affineSubspaceIncidences_empty_left {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] (S : Finset (AffineSubspace k E)) :
    affineSubspaceIncidences (∅ : Finset E) S = 0 := by
  classical
  rw [affineSubspaceIncidences_eq_card_filter]
  simp

@[simp, grind =]
theorem affineSubspaceIncidences_empty_right {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] (P : Finset E) :
    affineSubspaceIncidences P (∅ : Finset (AffineSubspace k E)) = 0 := by
  classical
  rw [affineSubspaceIncidences_eq_card_filter]
  simp

/-- Monotonicity of `affineSubspaceIncidences` in both point and subspace families. -/
@[gcongr]
theorem affineSubspaceIncidences_mono {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] {P₁ P₂ : Finset E} {S₁ S₂ : Finset (AffineSubspace k E)}
    (hP : P₁ ⊆ P₂) (hS : S₁ ⊆ S₂) :
    affineSubspaceIncidences P₁ S₁ ≤ affineSubspaceIncidences P₂ S₂ := by
  classical
  rw [affineSubspaceIncidences_eq_card_filter, affineSubspaceIncidences_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hS))

/-- Trivial Cartesian-product upper bound `affineSubspaceIncidences P S ≤ #P * #S`. -/
theorem affineSubspaceIncidences_le_card_mul_card {k V E : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V E] (P : Finset E) (S : Finset (AffineSubspace k E)) :
    affineSubspaceIncidences P S ≤ #P * #S := by
  classical
  rw [affineSubspaceIncidences_eq_card_filter, ← Finset.card_product]
  exact Finset.card_filter_le _ _

/-- Standard dot product $x \cdot y = x_1 y_1 + x_2 y_2 + x_3 y_3$ on $F \times F \times F$. -/
def tripleDot {F : Type*} [Semiring F] (x y : F × F × F) : F :=
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

theorem tripleDot_def {F : Type*} [Semiring F] (x y : F × F × F) :
    tripleDot x y = x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := rfl

@[simp, grind =]
theorem tripleDot_apply {F : Type*} [Semiring F] (x₁ x₂ x₃ y₁ y₂ y₃ : F) :
    tripleDot (x₁, x₂, x₃) (y₁, y₂, y₃) = x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := rfl

/-- Symmetry of `tripleDot`. -/
theorem tripleDot_comm {F : Type*} [CommSemiring F] (x y : F × F × F) :
    tripleDot x y = tripleDot y x := by
  simp only [tripleDot_def]
  ring

/-- Left additivity of `tripleDot`. -/
theorem tripleDot_add_left {F : Type*} [CommSemiring F] (x y z : F × F × F) :
    tripleDot (x + y) z = tripleDot x z + tripleDot y z := by
  simp only [tripleDot_def, Prod.fst_add, Prod.snd_add]
  ring

/-- Left scalar-multiplication linearity of `tripleDot`. -/
theorem tripleDot_smul_left {F : Type*} [CommSemiring F] (r : F) (x y : F × F × F) :
    tripleDot (r • x) y = r * tripleDot x y := by
  simp only [tripleDot_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Left subtraction linearity of `tripleDot`. -/
theorem tripleDot_sub_left {F : Type*} [CommRing F] (x y z : F × F × F) :
    tripleDot (x - y) z = tripleDot x z - tripleDot y z := by
  simp only [tripleDot_def, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The affine subspace $\{ x \in F^3 : x \cdot \nu = c \}$ in $F \times F \times F$ determined by
normal vector $\nu \in F^3$ and scalar $c \in F$. -/
def dotPlane {F : Type*} [CommRing F] (ν : F × F × F) (c : F) :
    AffineSubspace F (F × F × F) where
  carrier := {x : F × F × F | tripleDot x ν = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    change tripleDot (t • (p₁ - p₂) + p₃) ν = c
    rw [tripleDot_add_left, tripleDot_smul_left, tripleDot_sub_left, h₁, h₂, h₃]
    ring

theorem dotPlane_def {F : Type*} [CommRing F] (ν : F × F × F) (c : F) :
    (dotPlane ν c : Set (F × F × F)) = {x : F × F × F | tripleDot x ν = c} := rfl

@[simp, grind =]
theorem mem_dotPlane_iff {F : Type*} [CommRing F] {ν x : F × F × F} {c : F} :
    x ∈ dotPlane ν c ↔ tripleDot x ν = c := Iff.rfl

/-- Over a field $F$, `dotPlane ν c` is nonempty whenever $\nu \neq 0$. -/
theorem dotPlane_nonempty {F : Type*} [Field F] {ν : F × F × F} (hν : ν ≠ 0) (c : F) :
    (dotPlane ν c : Set (F × F × F)).Nonempty := by
  by_cases h1 : ν.1 ≠ 0
  · refine ⟨(c * ν.1⁻¹, 0, 0), ?_⟩
    change tripleDot (c * ν.1⁻¹, 0, 0) ν = c
    simp [tripleDot_def, mul_assoc, inv_mul_cancel₀ h1]
  · push Not at h1
    by_cases h2 : ν.2.1 ≠ 0
    · refine ⟨(0, c * ν.2.1⁻¹, 0), ?_⟩
      change tripleDot (0, c * ν.2.1⁻¹, 0) ν = c
      simp [tripleDot_def, mul_assoc, inv_mul_cancel₀ h2]
    · push Not at h2
      have h3 : ν.2.2 ≠ 0 := by
        intro h3
        exact hν (Prod.ext h1 (Prod.ext h2 h3))
      refine ⟨(0, 0, c * ν.2.2⁻¹), ?_⟩
      change tripleDot (0, 0, c * ν.2.2⁻¹) ν = c
      simp [tripleDot_def, mul_assoc, inv_mul_cancel₀ h3]

/-- An affine subspace $H$ is an affine hyperplane if it is nonempty and its direction is a
coatom (a maximal proper submodule) of the ambient vector space. -/
structure IsAffineHyperplane {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V]
    [AddTorsor V E] (H : AffineSubspace k E) : Prop where
  /-- An affine hyperplane is nonempty. -/
  nonempty : (H : Set E).Nonempty
  /-- The direction of an affine hyperplane is a coatom in the lattice of submodules. -/
  isCoatom_direction : IsCoatom H.direction

/-- Over a field $F$, whenever $\nu \neq 0$, `dotPlane ν c` is an affine hyperplane in $F^3$. -/
theorem isHyperplane_dotPlane {F : Type*} [Field F] {ν : F × F × F} (hν : ν ≠ 0) (c : F) :
    IsAffineHyperplane (dotPlane ν c) := by
  obtain ⟨p₀, hp₀⟩ := dotPlane_nonempty hν c
  have hp₀' : p₀ ∈ dotPlane ν c := hp₀
  refine ⟨⟨p₀, hp₀⟩, ?_⟩
  let φ : (F × F × F) →ₗ[F] F :=
    { toFun := fun x ↦ tripleDot x ν
      map_add' := fun x y ↦ tripleDot_add_left x y ν
      map_smul' := fun r x ↦ by simp [tripleDot_smul_left] }
  have hdir : (dotPlane ν c).direction = LinearMap.ker φ := by
    ext v
    constructor
    · intro hv
      have hv' : v +ᵥ p₀ ∈ dotPlane ν c := AffineSubspace.vadd_mem_of_mem_direction hv hp₀'
      rw [mem_dotPlane_iff] at hp₀' hv'
      change tripleDot v ν = 0
      have hadd : tripleDot (v + p₀) ν = c := hv'
      rw [tripleDot_add_left, hp₀'] at hadd
      exact add_right_cancel (hadd.trans (zero_add c).symm)
    · intro hv
      have hv0 : tripleDot v ν = 0 := hv
      have hpv : v + p₀ ∈ dotPlane ν c := by
        rw [mem_dotPlane_iff, tripleDot_add_left, hv0, zero_add]
        exact hp₀'
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hpv hp₀'
  rw [hdir]
  obtain ⟨w₀, hw₀⟩ : ∃ w : F × F × F, φ w ≠ 0 := by
    obtain ⟨x, hx⟩ := dotPlane_nonempty hν 1
    exact ⟨x, by change tripleDot x ν ≠ 0; rw [hx]; exact one_ne_zero⟩
  refine ⟨fun htop ↦ ?_, fun W hW ↦ ?_⟩
  · have hw_ker : w₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    exact hw₀ hw_ker
  · obtain ⟨w, hwW, hw_ker⟩ := IsConcreteLE.exists_of_lt hW
    have hφw : φ w ≠ 0 := hw_ker
    rw [eq_top_iff]
    intro x _
    have hx_ker : x - (φ x * (φ w)⁻¹) • w ∈ LinearMap.ker φ := by
      change φ (x - (φ x * (φ w)⁻¹) • w) = 0
      rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφw, mul_one, sub_self]
    have hx_mem : (x - (φ x * (φ w)⁻¹) • w) + (φ x * (φ w)⁻¹) • w ∈ W :=
      W.add_mem (hW.le hx_ker) (W.smul_mem _ hwW)
    simpa [sub_add_cancel] using hx_mem

/-- Normalized normal-constant equality for unit-last-coordinate planes:
`dotPlane (a, b, 1) c₁ = dotPlane (a', b', 1) c₂` holds if and only if
$(a, b, c_1) = (a', b', c_2)$. -/
theorem dotPlane_unit_last_eq_iff {F : Type*} [Field F] {a b c₁ a' b' c₂ : F} :
    dotPlane (a, b, 1) c₁ = dotPlane (a', b', 1) c₂ ↔ a = a' ∧ b = b' ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmem : ∀ x : F × F × F, tripleDot x (a, b, 1) = c₁ ↔ tripleDot x (a', b', 1) = c₂ :=
      fun x ↦ by simpa only [mem_dotPlane_iff] using SetLike.ext_iff.mp h x
    have hc : c₁ = c₂ := by
      have h0 := (hmem (0, 0, c₁)).mp (by simp [tripleDot_def])
      simpa [tripleDot_def] using h0
    subst hc
    have ha : a = a' := by
      have h1 := (hmem (1, 0, c₁ - a)).mp (by simp [tripleDot_def])
      simp only [tripleDot_apply, one_mul, zero_mul, mul_one, add_zero] at h1
      linear_combination -h1
    have hb : b = b' := by
      have h2 := (hmem (0, 1, c₁ - b)).mp (by simp [tripleDot_def])
      simp only [tripleDot_apply, zero_mul, one_mul, mul_one, zero_add] at h2
      linear_combination -h2
    exact ⟨ha, hb, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

end AffinePlanes

/-! ### 2. Projective bridge and Rudnev's point-plane incidence theorem -/

section RudnevTheorem

private theorem exists_dotPlane_of_isHyperplane {F : Type*} [Field F]
    {H : AffineSubspace F (F × F × F)} (hH : IsAffineHyperplane H) :
    ∃ (ν : F × F × F) (c : F), ν ≠ 0 ∧ H = dotPlane ν c := by
  obtain ⟨p₀, hp₀⟩ := hH.nonempty
  have hp₀H : p₀ ∈ H := hp₀
  obtain ⟨v₀, -, hv₀_not⟩ :=
    IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hH.isCoatom_direction.1)
  have hsup_gt : H.direction < H.direction ⊔ Submodule.span F ({v₀} : Set (F × F × F)) :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      hv₀_not (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₀))
  have hsup_top : H.direction ⊔ Submodule.span F ({v₀} : Set (F × F × F)) = ⊤ :=
    hH.isCoatom_direction.2 _ hsup_gt
  have hdecomp : ∀ x : F × F × F, ∃ r : F, x - r • v₀ ∈ H.direction := by
    intro x
    have hx_top : x ∈ H.direction ⊔ Submodule.span F ({v₀} : Set (F × F × F)) :=
      hsup_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx_top with ⟨w, hw, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    exact ⟨r, by rwa [add_sub_cancel_right]⟩
  have huniq : ∀ (x : F × F × F) {r₁ r₂ : F},
      x - r₁ • v₀ ∈ H.direction → x - r₂ • v₀ ∈ H.direction → r₁ = r₂ := by
    intro x r₁ r₂ h₁ h₂
    by_contra hne
    have hdiff : (r₂ - r₁) • v₀ ∈ H.direction := by
      have hsub := H.direction.sub_mem h₁ h₂
      have heq : (x - r₁ • v₀) - (x - r₂ • v₀) = (r₂ - r₁) • v₀ := by
        rw [sub_smul]
        abel
      rwa [heq] at hsub
    have hne' : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hv₀_mem : v₀ ∈ H.direction := by
      have hsmul := H.direction.smul_mem (r₂ - r₁)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at hsmul
    exact hv₀_not hv₀_mem
  let φfun : (F × F × F) → F := fun x ↦ (hdecomp x).choose
  have hφ_mem : ∀ x : F × F × F, x - φfun x • v₀ ∈ H.direction := fun x ↦ (hdecomp x).choose_spec
  let φ : (F × F × F) →ₗ[F] F :=
    { toFun := φfun
      map_add' := fun x y ↦ by
        apply huniq (x + y) (hφ_mem (x + y))
        have hsum := H.direction.add_mem (hφ_mem x) (hφ_mem y)
        have heq : (x - φfun x • v₀) + (y - φfun y • v₀) =
            (x + y) - (φfun x + φfun y) • v₀ := by
          rw [add_smul]
          abel
        rwa [heq] at hsum
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        apply huniq (a • x) (hφ_mem (a • x))
        have hsmul := H.direction.smul_mem a (hφ_mem x)
        rwa [smul_sub, smul_smul] at hsmul }
  have hφ_ker : ∀ w ∈ H.direction, φ w = 0 := by
    intro w hw
    exact huniq w (hφ_mem w) (by simpa using hw)
  have hφ_v₀ : φ v₀ = 1 :=
    huniq v₀ (hφ_mem v₀) (by simp)
  let ν : F × F × F := (φ (1, 0, 0), φ (0, 1, 0), φ (0, 0, 1))
  have hφ_eq : ∀ x : F × F × F, tripleDot x ν = φ x := fun x ↦ by
    have hx : x = x.1 • ((1 : F), (0 : F), (0 : F)) +
        x.2.1 • ((0 : F), (1 : F), (0 : F)) + x.2.2 • ((0 : F), (0 : F), (1 : F)) := by
      ext <;> simp
    conv_rhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul, tripleDot_def, ν]
  have hν_ne : ν ≠ 0 := by
    intro hν0
    have h0 : φ v₀ = 0 := by rw [← hφ_eq v₀, hν0]; simp [tripleDot_def]
    exact one_ne_zero (hφ_v₀.symm.trans h0)
  refine ⟨ν, φ p₀, hν_ne, ?_⟩
  ext x
  rw [mem_dotPlane_iff, hφ_eq, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀H, vsub_eq_sub]
  constructor
  · intro hmem
    have hsub0 : φ (x - p₀) = 0 := hφ_ker (x - p₀) hmem
    rwa [map_sub, sub_eq_zero] at hsub0
  · intro heq
    have hsub0 : φ (x - p₀) = 0 := by rw [map_sub, heq, sub_self]
    have hmem := hφ_mem (x - p₀)
    change (x - p₀) - φ (x - p₀) • v₀ ∈ H.direction at hmem
    rwa [hsub0, zero_smul, sub_zero] at hmem

private noncomputable def hyperplaneToProj {F : Type*} [Field F]
    (H : {H : AffineSubspace F (F × F × F) // IsAffineHyperplane H}) : ℙ F (Fin 4 → F) :=
  let ν := (exists_dotPlane_of_isHyperplane H.2).choose
  let c := (exists_dotPlane_of_isHyperplane H.2).choose_spec.choose
  have hν : ν ≠ 0 := (exists_dotPlane_of_isHyperplane H.2).choose_spec.choose_spec.1
  Projectivization.mk F ![-c, ν.1, ν.2.1, ν.2.2] fun h0 ↦
    hν (Prod.ext (congr_fun h0 1) (Prod.ext (congr_fun h0 2) (congr_fun h0 3)))

private theorem orthogonal_tupleChartEmbedding_hyperplaneToProj_iff {F : Type*} [Field F]
    (x : F × F × F) (H : {H : AffineSubspace F (F × F × F) // IsAffineHyperplane H}) :
    (Projectivization.tupleChartEmbedding F 0 x).orthogonal (hyperplaneToProj H) ↔ x ∈ H.1 := by
  set ν := (exists_dotPlane_of_isHyperplane H.2).choose
  set c := (exists_dotPlane_of_isHyperplane H.2).choose_spec.choose
  have hH_mem : x ∈ H.1 ↔ tripleDot x ν = c := by
    have hH_eq := (exists_dotPlane_of_isHyperplane H.2).choose_spec.choose_spec.2
    exact (SetLike.ext_iff.mp hH_eq x).trans mem_dotPlane_iff
  rw [hH_mem, Projectivization.tupleChartEmbedding_apply,
    Projectivization.affineChartEmbedding_apply, hyperplaneToProj, Projectivization.orthogonal_mk,
    dotProduct, Fin.sum_univ_four]
  have h0 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![x.1, x.2.1, x.2.2] 0 = 1 :=
    Fin.insertNth_apply_same 0 1 _
  have h1 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![x.1, x.2.1, x.2.2] 1 = x.1 :=
    Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 1) 1 _
  have h2 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![x.1, x.2.1, x.2.2] 2 = x.2.1 :=
    Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 2) 1 _
  have h3 : Fin.insertNth (α := fun _ ↦ F) 0 1 ![x.1, x.2.1, x.2.2] 3 = x.2.2 :=
    Fin.insertNth_apply_above (by decide : (0 : Fin 4) < 3) 1 _
  rw [h0, h1, h2, h3]
  change 1 * (-c) + x.1 * ν.1 + x.2.1 * ν.2.1 + x.2.2 * ν.2.2 = 0 ↔
    x.1 * ν.1 + x.2.1 * ν.2.1 + x.2.2 * ν.2.2 = c
  constructor <;> intro h <;> linear_combination h

private theorem hyperplaneToProj_injective {F : Type*} [Field F] :
    Function.Injective (hyperplaneToProj (F := F)) := by
  intro H₁ H₂ hEq
  ext x
  rw [← orthogonal_tupleChartEmbedding_hyperplaneToProj_iff x H₁,
    ← orthogonal_tupleChartEmbedding_hyperplaneToProj_iff x H₂, hEq]

/-- Bridge between `affineSubspaceIncidences` on affine planes in $F^3$ and projective
`Projectivization.hyperplaneIncidences` in $\mathbb{P}^3(F)$. -/
theorem affineSubspaceIncidences_eq_hyperplaneIncidences
    {F : Type*} [Field F] (P : Finset (F × F × F))
    (S : Finset (AffineSubspace F (F × F × F)))
    (hS : ∀ π ∈ S, IsAffineHyperplane π) :
    ∃ Q : Finset (ℙ F (Fin 4 → F)), #Q = #S ∧
      affineSubspaceIncidences P S =
        Projectivization.hyperplaneIncidences
          (P.map (Projectivization.tupleChartEmbedding F 0)) Q := by
  classical
  let emb : {H : AffineSubspace F (F × F × F) // IsAffineHyperplane H} ↪ ℙ F (Fin 4 → F) :=
    ⟨hyperplaneToProj, hyperplaneToProj_injective⟩
  let Ssub : Finset {H : AffineSubspace F (F × F × F) // IsAffineHyperplane H} :=
    S.attach.map ⟨fun π ↦ ⟨π.1, hS π.1 π.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Q : Finset (ℙ F (Fin 4 → F)) := Ssub.map emb
  have hQcard : #Q = #S := by
    simp [Q, Ssub]
  refine ⟨Q, hQcard, ?_⟩
  rw [affineSubspaceIncidences_eq_card_filter, Projectivization.hyperplaneIncidences_eq_card_filter]
  refine Finset.card_bij
    (fun x hx ↦ (Projectivization.tupleChartEmbedding F 0 x.1,
      hyperplaneToProj ⟨x.2, hS x.2 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2⟩))
    (fun ⟨p, π⟩ hx ↦ ?_)
    (fun ⟨p₁, π₁⟩ _ ⟨p₂, π₂⟩ _ hEq ↦ ?_)
    (fun ⟨u, v⟩ huv ↦ ?_)
  · rcases Finset.mem_filter.mp hx with ⟨hpπ, hinc⟩
    rcases Finset.mem_product.mp hpπ with ⟨hp, hπ⟩
    have hvQ : hyperplaneToProj ⟨π, hS π hπ⟩ ∈ Q := by
      simp only [Q, Ssub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨π, hS π hπ, ⟨π, hπ, rfl⟩, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_map_of_mem _ hp, hvQ⟩, ?_⟩
    exact (orthogonal_tupleChartEmbedding_hyperplaneToProj_iff p ⟨π, hS π hπ⟩).mpr hinc
  · have hp : p₁ = p₂ :=
      (Projectivization.tupleChartEmbedding F 0).injective (Prod.mk.inj hEq).1
    have hπ : π₁ = π₂ :=
      congrArg Subtype.val (hyperplaneToProj_injective (Prod.mk.inj hEq).2)
    exact Prod.ext hp hπ
  · rcases Finset.mem_filter.mp huv with ⟨hmem, horth⟩
    rcases Finset.mem_product.mp hmem with ⟨hu, hv⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨⟨π, hπ_hyp⟩, hπ_sub, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨⟨π', hπ'S⟩, -, hπ_eq⟩ := Finset.mem_map.mp hπ_sub
    have hπ_val : π' = π := congrArg Subtype.val hπ_eq
    subst hπ_val
    have hinc : p ∈ π' :=
      (orthogonal_tupleChartEmbedding_hyperplaneToProj_iff p ⟨π', hπ_hyp⟩).mp horth
    exact ⟨(p, π'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hπ'S⟩, hinc⟩, rfl⟩

universe u in
/-- **Rudnev's point-plane incidence theorem** over fields of positive characteristic: for every
$C_0 \ge 0$, there exists an absolute constant $C > 0$ such that for every field $F$ in `Type u`
of characteristic $p \neq 0$, every finite point set $P \subseteq F^3$, and every finite family
$S$ of affine planes in $F^3$ satisfying $|P| = |S| \le C_0 p^2$, the number of point-plane
incidences satisfies $I(P, S) \le C (|P|^{3/2} + k |P|)$, where
$k = \mathrm{affineMaxCollinear}\, P$ is the maximum number of collinear points in $P$. -/
theorem exists_const_rudnev_point_plane_charP {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p], p ≠ 0 →
        ∀ (P : Finset (F × F × F)) (S : Finset (AffineSubspace F (F × F × F))),
          (∀ π ∈ S, IsAffineHyperplane π) →
          #P = #S → (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (affineSubspaceIncidences P S : ℝ) ≤
              C * ((#P : ℝ) ^ (3 / 2 : ℝ) +
                (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    Projectivization.exists_const_hyperplaneIncidences_le_of_card_le_mul_sq.{u} hC₀
  refine ⟨2 * C₁, by positivity, fun F _ p _ hp P S hS hPS hPcard ↦ ?_⟩
  obtain ⟨Q, hQcard, hinc⟩ :=
    affineSubspaceIncidences_eq_hyperplaneIncidences P S hS
  let Pproj : Finset (ℙ F (Fin 4 → F)) := P.map (Projectivization.tupleChartEmbedding F 0)
  have hPproj_card : #Pproj = #P := Finset.card_map _
  have hQP_eq : #Q = #P := hQcard.trans hPS.symm
  have hbound := hC₁ F p hp Pproj Q (by simpa only [hPproj_card] using hPcard)
  have hcol : Projectivization.maxCollinear Pproj = Projectivization.affineMaxCollinear P :=
    (Projectivization.affineMaxCollinear_eq_maxCollinear_tupleChartEmbedding 0 P).symm
  have hrpow : (#P : ℝ) * Real.sqrt (#P : ℝ) = (#P : ℝ) ^ (3 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (#P : ℝ) := Nat.cast_nonneg _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hnn (by norm_num)]
    norm_num
  rw [hinc]
  calc
    (Projectivization.hyperplaneIncidences Pproj Q : ℝ)
      ≤ C₁ * ((#Q : ℝ) * Real.sqrt (#Pproj : ℝ) + (#Pproj : ℝ) * Real.sqrt (#Q : ℝ) +
          (Projectivization.maxCollinear Pproj : ℝ) * ((#Pproj : ℝ) + (#Q : ℝ))) := hbound
    _ = C₁ * (2 * (#P : ℝ) ^ (3 / 2 : ℝ) +
          2 * ((Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ))) := by
        rw [hPproj_card, hQP_eq, hcol, ← hrpow]
        ring
    _ = (2 * C₁) * ((#P : ℝ) ^ (3 / 2 : ℝ) +
          (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) := by ring

/-- **Rudnev's point-plane incidence theorem** in $\mathbb{F}_p^3$: for every $C_0 \ge 0$, there
exists an absolute constant $C > 0$ such that for every odd prime $p$, every finite point set
$P \subseteq \mathbb{F}_p^3$, and every finite family $S$ of affine planes in $\mathbb{F}_p^3$
satisfying $|P| = |S| \le C_0 p^2$, the number of point-plane incidences satisfies
$I(P, S) \le C (|P|^{3/2} + k |P|)$, where $k = \mathrm{affineMaxCollinear}\, P$ is the maximum
number of collinear points in $P$. -/
theorem exists_const_rudnev_point_plane_zmod {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ (P : Finset (ZMod p × ZMod p × ZMod p))
          (S : Finset (AffineSubspace (ZMod p) (ZMod p × ZMod p × ZMod p))),
          (∀ π ∈ S, IsAffineHyperplane π) →
          #P = #S → (#P : ℝ) ≤ C₀ * (p : ℝ) ^ 2 →
            (affineSubspaceIncidences P S : ℝ) ≤
              C * ((#P : ℝ) ^ (3 / 2 : ℝ) +
                (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_const_rudnev_point_plane_charP.{0} hC₀
  refine ⟨C, hCpos, fun p _ _ P S hS hPS hPcard ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  exact hC (ZMod p) p hp_prime.ne_zero P S hS hPS hPcard

end RudnevTheorem

end Papers.arxiv_1610_03172
