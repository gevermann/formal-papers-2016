module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "From observables and
   states to Hilbert space and back: a 2-categorical adjunction", arXiv:1609.08975 (v2),
   https://arxiv.org/abs/1609.08975, DOI: https://doi.org/10.1007/s10485-018-9522-6. Original
   paper copyright (c) 2016 Arthur J. Parzygnat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_1609_08975.Bicategory
public import Papers.arxiv_1609_08975.StatesAndReps
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness

/-!
# The GNS Construction and Oplax Naturality

This module formalizes Section 3 and the Section 4 same-algebra GNS intertwiner remark of
Arthur J. Parzygnat, *"From observables and states to Hilbert space and back: a 2-categorical
adjunction"* (`arXiv:1609.08975v2`), under standard Lean axioms. It bridges `State` to Mathlib's
`PositiveLinearMap.GNS` / `gnsStarAlgHom` and TauCeti's `toGNS` / `gnsVector` / `gnsEquiv` via
`CStarAlgebra.spectralOrder`, keeping the public interface purely in terms of `RepObj`, `gnsRep`,
`gnsClass`, and `gnsVector`.

## Main declarations

* `Papers.arxiv_1609_08975.state_star_mul_conj_symm`, `state_cauchySchwarz_norm_sq`: conjugate
  symmetry and Cauchy–Schwarz for $(b, a) \mapsto \omega(b^* a)$.
* `Papers.arxiv_1609_08975.State.nullIdeal`: Gelfand left ideal $\mathcal{N}_\omega$, with
  `mem_nullIdeal_iff`, `map_star_mul_eq_zero_of_mem_nullIdeal`,
  `map_mul_star_eq_zero_of_mem_nullIdeal`, `mul_mem_nullIdeal`, and `nullIdeal_pullback_map`.
* `Papers.arxiv_1609_08975.gnsRep`, `gnsClass`, `gnsVector`: canonical GNS representation,
  class map $a \mapsto [a]$, and unit cyclic vector $[1]$, with `gnsClass_eq_zero_iff` and
  `gnsClass_eq_iff`.
* `Papers.arxiv_1609_08975.gnsUniversalIsometry`, `gnsUniversalEquiv`: universal isometric
  and unitary intertwiners from `gnsRep ω` into vector realizations of `ω`.
* `Papers.arxiv_1609_08975.gnsFunctor`, `gnsIntertwiner`, `gnsNatTrans`, `gnsOplaxTrans`:
  GNS functor, pullback intertwiners, naturality squares, and oplax naturality.
* `Papers.arxiv_1609_08975.statesWithMorGnsIntertwiner`: GNS intertwiner for `StatesWithMor`.

## Source correspondence

* Section 3:
  - Construction 3.1, Eqs. (3.2), (3.5)–(3.6), (3.10), (3.12)–(3.13):
    `state_star_mul_conj_symm`, `state_cauchySchwarz_norm_sq`, `State.nullIdeal`, `gnsRep`,
    `gnsClass`, `gnsVector`, `gnsUniversalIsometry`, `gnsUniversalEquiv`.
  - Construction 3.17, Eqs. (3.18)–(3.19), (3.21), (3.24): `State.nullIdeal_pullback_map`,
    `gnsFunctor`, `gnsIntertwiner`, `gnsNatTrans`.
  - Theorem 3.26: `gnsIntertwiner_id`, `gnsIntertwiner_comp`, `gnsOplaxTrans`.
* Section 4 (lines 1550–1554): `statesWithMorGnsIntertwiner`.

## Formalization notes

* Section 4 (lines 1550–1554 of `arXiv:1609.08975v2`): a passing motivational sentence mentions
  defining a functor `states(A) → Rep(A)` using `GNS_A` on objects and `GNS_φ` on morphisms. For
  `φ : ω ⟶ μ` (`μ ∘ φ = ω`), the induced map `L_φ([a]) = [φ(a)]` intertwines `π_ω` with the
  pulled-back action `π_μ ∘ φ` (`statesWithMorGnsIntertwiner`), rather than `π_μ` when `φ` is
  nontrivial (`statesWithMorGnsIntertwiner_pauliX_not_same_rep` in
  `Papers.arxiv_1609_08975.Examples`); see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1609_08975

open CategoryTheory CategoryTheory.Bicategory
open scoped ComplexOrder CStarAlgebra InnerProductSpace CategoryTheory.Bicategory
  CategoryTheory.Oplax.OplaxTrans CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

universe u

/-! ### Bridge to Mathlib and TauCeti positive linear functionals -/

private noncomputable def State.toSpectralPLM {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) :
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    A →ₚ[ℂ] ℂ :=
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  PositiveLinearMap.mk₀ ω.toContinuousLinearMap.toLinearMap fun _ hx ↦ ω.map_nonneg hx

private lemma State.toSpectralPLM_apply {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) (a : A) : ω.toSpectralPLM a = ω a := rfl

private lemma linearIsometry_adjoint_comp_self {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (L : E →ₗᵢ[ℂ] F) :
    L.toContinuousLinearMap.adjoint.comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ E := by
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply, L.coe_toContinuousLinearMap, L.inner_map_map]

/-! ### Sesquilinear form, Cauchy–Schwarz, and the Gelfand left ideal -/

section SesquilinearAndNullIdeal

variable {A : Type u} [CStarAlgebra A]

/-- Conjugate symmetry of the GNS sesquilinear pairing $(b, a) \mapsto \omega(b^* a)$. -/
theorem state_star_mul_conj_symm (ω : State.{u} A) (a b : A) :
    ω (star b * a) = star (ω (star a * b)) := by
  rw [← ω.map_star, star_mul, star_star]

/-- The Cauchy–Schwarz inequality for a state $\omega$ on a unital $C^*$-algebra:
$|\omega(b^* a)|^2 \le \mathrm{Re}\,\omega(b^* b)\,\mathrm{Re}\,\omega(a^* a)$. -/
theorem state_cauchySchwarz_norm_sq (ω : State.{u} A) (a b : A) :
    ‖ω (star b * a)‖ ^ 2 ≤ (ω (star b * b)).re * (ω (star a * a)).re := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  have hre {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
    simpa using congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hz).symm
  simpa only [State.toSpectralPLM_apply, hre (ω.map_star_mul_self_nonneg b),
    hre (ω.map_star_mul_self_nonneg a)] using
    PositiveLinearMap.norm_map_star_mul_sq_le ω.toSpectralPLM b a

end SesquilinearAndNullIdeal

namespace State

section NullIdeal

variable {A : Type u} [CStarAlgebra A] (ω : State.{u} A)

private lemma map_star_mul_eq_zero_of_sq_eq_zero {x : A}
    (hx : ω (star x * x) = 0) (a : A) : ω (star a * x) = 0 := by
  have hle : ‖ω (star a * x)‖ ^ 2 ≤ 0 := by simpa [hx] using state_cauchySchwarz_norm_sq ω x a
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖ω (star a * x)‖, norm_nonneg (ω (star a * x))])

private lemma map_mul_star_eq_zero_of_sq_eq_zero {x : A}
    (hx : ω (star x * x) = 0) (a : A) : ω (star x * a) = 0 := by
  rw [state_star_mul_conj_symm, map_star_mul_eq_zero_of_sq_eq_zero ω hx a, star_zero]

/-- The Gelfand null space $\mathcal{N}_\omega = \{x \in A : \omega(x^* x) = 0\}$ of a state
`ω : State A`, equipped as a complex linear subspace of `A`. -/
def nullIdeal : Submodule ℂ A where
  carrier := {x : A | ω (star x * x) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hxy := map_mul_star_eq_zero_of_sq_eq_zero ω hx y
    have hyx := map_star_mul_eq_zero_of_sq_eq_zero ω hx y
    change ω (star (x + y) * (x + y)) = 0
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add, hx, hy, hxy, hyx]
    simp
  smul_mem' c {x} hx := by
    change ω (star (c • x) * (c • x)) = 0
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, hx, smul_zero]

/-- Membership in the Gelfand null ideal: $x \in \mathcal{N}_\omega \iff \omega(x^* x) = 0$. -/
@[simp]
lemma mem_nullIdeal_iff (x : A) : x ∈ ω.nullIdeal ↔ ω (star x * x) = 0 := Iff.rfl

/-- If $x \in \mathcal{N}_\omega$, then $\omega(a^* x) = 0$ for all $a \in A$. -/
theorem map_star_mul_eq_zero_of_mem_nullIdeal {x : A} (hx : x ∈ ω.nullIdeal) (a : A) :
    ω (star a * x) = 0 := map_star_mul_eq_zero_of_sq_eq_zero ω hx a

/-- If $x \in \mathcal{N}_\omega$, then $\omega(x^* a) = 0$ for all $a \in A$. -/
theorem map_mul_star_eq_zero_of_mem_nullIdeal {x : A} (hx : x ∈ ω.nullIdeal) (a : A) :
    ω (star x * a) = 0 := map_mul_star_eq_zero_of_sq_eq_zero ω hx a

/-- Left-ideal closure of the Gelfand null ideal: if $x \in \mathcal{N}_\omega$ and $a \in A$,
then $ax \in \mathcal{N}_\omega$. -/
theorem mul_mem_nullIdeal (a : A) {x : A} (hx : x ∈ ω.nullIdeal) : a * x ∈ ω.nullIdeal := by
  rw [mem_nullIdeal_iff, star_mul, mul_assoc]
  exact ω.map_mul_star_eq_zero_of_mem_nullIdeal hx (star a * (a * x))

/-- Compatibility of Gelfand null ideals under pullback: if $x' \in \mathcal{N}_{\omega \circ f}$,
then $f(x') \in \mathcal{N}_\omega$. -/
theorem nullIdeal_pullback_map {A' : Type*} [CStarAlgebra A'] (f : A' →⋆ₐ[ℂ] A)
    {x' : A'} (hx' : x' ∈ (ω.pullback f).nullIdeal) : f x' ∈ ω.nullIdeal := by
  rw [mem_nullIdeal_iff] at hx' ⊢
  simpa [State.pullback_apply, StarHomClass.map_star, map_mul] using hx'

end NullIdeal

end State

/-! ### The canonical GNS representation, class map, and cyclic vector -/

section CanonicalGNS

variable {A : Type u} [CStarAlgebra A] (ω : State.{u} A)

/-- The canonical GNS Hilbert-space representation $(\pi_\omega, \mathcal{H}_\omega)$ associated
to a state `ω : State A`. -/
noncomputable def gnsRep : RepObj.{u} A :=
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  { Space := PositiveLinearMap.GNS ω.toSpectralPLM
    rep := PositiveLinearMap.gnsStarAlgHom ω.toSpectralPLM }

/-- The quotient class map $a \mapsto [a]$ from `A` into `(gnsRep ω).Space`. -/
noncomputable def gnsClass : A →L[ℂ] (gnsRep ω).Space :=
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  PositiveLinearMap.toGNS ω.toSpectralPLM

/-- The canonical unit cyclic vector $\xi_\omega = [1]$ in `(gnsRep ω).Space`. -/
noncomputable def gnsVector : (gnsRep ω).Space :=
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  PositiveLinearMap.gnsVector ω.toSpectralPLM

/-- The inner product of two GNS classes recovers
$\langle [b], [a] \rangle_\omega = \omega(b^* a)$. -/
@[simp]
theorem gnsClass_inner (b a : A) : ⟪gnsClass ω b, gnsClass ω a⟫_ℂ = ω (star b * a) := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  change ⟪(ω.toSpectralPLM.toGNS b), (ω.toSpectralPLM.toGNS a)⟫_ℂ = ω (star b * a)
  simp [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.inner_coe,
    PositiveLinearMap.preGNS_inner_def, State.toSpectralPLM_apply]

/-- The squared GNS norm of a class $[a]$ equals $\omega(a^* a)$. -/
theorem gnsClass_norm_sq (a : A) : (‖gnsClass ω a‖ ^ 2 : ℂ) = ω (star a * a) := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  change (‖ω.toSpectralPLM.toGNS a‖ ^ 2 : ℂ) = ω (star a * a)
  simp [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
    PositiveLinearMap.preGNS_norm_sq, State.toSpectralPLM_apply]

/-- The GNS class map is contractive: `‖gnsClass ω a‖ ≤ ‖a‖`. -/
theorem norm_gnsClass_le (a : A) : ‖gnsClass ω a‖ ≤ ‖a‖ := by
  have hc : ‖gnsClass ω a‖ ^ 2 = (ω (star a * a)).re := by
    simpa [← Complex.ofReal_pow] using congrArg Complex.re (gnsClass_norm_sq ω a)
  have hsq : ‖gnsClass ω a‖ ^ 2 ≤ ‖a‖ ^ 2 := hc ▸ le_trans (Complex.re_le_norm _)
    ((ω.norm_apply_le (star a * a)).trans_eq (by rw [CStarRing.norm_star_mul_self, sq]))
  nlinarith [norm_nonneg (gnsClass ω a), norm_nonneg a]

/-- Left multiplication formula for the GNS action on classes: $\pi_\omega(a)[b] = [ab]$. -/
@[simp]
theorem gnsRep_apply_gnsClass (a b : A) :
    (gnsRep ω).rep a (gnsClass ω b) = gnsClass ω (a * b) := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  change ω.toSpectralPLM.gnsStarAlgHom a (ω.toSpectralPLM.toGNS b) = ω.toSpectralPLM.toGNS (a * b)
  simp [PositiveLinearMap.gnsStarAlgHom_apply, PositiveLinearMap.toGNS_apply]

/-- The GNS classes $\{[a] : a \in A\}$ form a dense subspace of `(gnsRep ω).Space`. -/
theorem gnsClass_denseRange : DenseRange (gnsClass ω) := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  exact ω.toSpectralPLM.denseRange_toGNS

/-- The canonical GNS vector equals the class of the identity: `gnsVector ω = gnsClass ω 1`. -/
theorem gnsVector_eq_gnsClass : gnsVector ω = gnsClass ω 1 := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  change ω.toSpectralPLM.gnsVector = ω.toSpectralPLM.toGNS 1
  simp [PositiveLinearMap.gnsVector_def, PositiveLinearMap.toGNS_apply]

/-- The canonical GNS vector has norm `1`. -/
theorem norm_gnsVector : ‖gnsVector ω‖ = 1 := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  exact ω.toSpectralPLM.norm_gnsVector ω.map_one

/-- Acting on `gnsVector ω` produces the class of the acting element:
$\pi_\omega(a)\xi_\omega = [a]$. -/
@[simp]
theorem gnsRep_apply_gnsVector (a : A) : (gnsRep ω).rep a (gnsVector ω) = gnsClass ω a := by
  rw [gnsVector_eq_gnsClass, gnsRep_apply_gnsClass, mul_one]

/-- The orbit of `gnsVector ω` under `(gnsRep ω).rep` is dense in `(gnsRep ω).Space`. -/
theorem gnsVector_denseRange : DenseRange (fun a : A ↦ (gnsRep ω).rep a (gnsVector ω)) := by
  simpa only [gnsRep_apply_gnsVector] using gnsClass_denseRange ω

/-- Pairing `gnsVector ω` with a class `[a]` recovers `ω a`. -/
@[simp]
theorem inner_gnsVector_gnsClass (a : A) : ⟪gnsVector ω, gnsClass ω a⟫_ℂ = ω a := by
  rw [gnsVector_eq_gnsClass, gnsClass_inner, star_one, one_mul]

/-- The GNS vector state recovers `ω`:
$\langle \xi_\omega, \pi_\omega(a)\xi_\omega \rangle_\omega = \omega(a)$. -/
@[simp↓]
theorem inner_gnsVector_gnsRep (a : A) :
    ⟪gnsVector ω, (gnsRep ω).rep a (gnsVector ω)⟫_ℂ = ω a := by
  rw [gnsRep_apply_gnsVector, inner_gnsVector_gnsClass]

/-- A class $[a] \in \mathcal{H}_\omega$ vanishes iff $a \in \mathcal{N}_\omega$. -/
theorem gnsClass_eq_zero_iff (a : A) : gnsClass ω a = 0 ↔ a ∈ ω.nullIdeal := by
  rw [State.mem_nullIdeal_iff, ← gnsClass_norm_sq, sq_eq_zero_iff]; simp [norm_eq_zero]

/-- Two elements $a, b \in A$ define the same class $[a] = [b]$ iff
$a - b \in \mathcal{N}_\omega$. -/
theorem gnsClass_eq_iff (a b : A) : gnsClass ω a = gnsClass ω b ↔ a - b ∈ ω.nullIdeal := by
  rw [← sub_eq_zero, ← map_sub (gnsClass ω), gnsClass_eq_zero_iff]

end CanonicalGNS

/-! ### Universal property and unitary uniqueness of the GNS representation -/

section UniversalProperty

variable {A : Type u} [CStarAlgebra A]
  (ω : State.{u} A) (r : RepObj.{u} A) (ξ : r.Space)

section UniversalIsometry

variable (hω : ∀ a : A, ⟪ξ, r.rep a ξ⟫_ℂ = ω a)

/-- Given a representation `r : RepObj A` and vector `ξ : r.Space` realizing `ω` via
$\langle \xi, r.\mathrm{rep}(a)\xi \rangle = \omega(a)$, `gnsUniversalIsometry` is the canonical
linear isometry `(gnsRep ω).Space →ₗᵢ[ℂ] r.Space` sending `[a]` to `r.rep a ξ`. -/
noncomputable def gnsUniversalIsometry : (gnsRep ω).Space →ₗᵢ[ℂ] r.Space :=
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  LinearMap.extendOfIsometry
    { toFun := fun a ↦ r.rep a ξ
      map_add' := fun a b ↦ by simp, map_smul' := fun c a ↦ by simp }
    (e := (gnsClass ω).toLinearMap) (by simpa using gnsClass_denseRange ω)
    fun a ↦ PositiveLinearMap.norm_apply_eq_norm_toGNS ω.toSpectralPLM
      r.rep.toNonUnitalStarAlgHom ξ hω a

@[simp]
theorem gnsUniversalIsometry_apply_gnsClass (a : A) :
    gnsUniversalIsometry ω r ξ hω (gnsClass ω a) = r.rep a ξ := by
  dsimp only [gnsUniversalIsometry]; exact LinearMap.extendOfIsometry_eq _ _ _ a

theorem gnsUniversalIsometry_apply_gnsVector :
    gnsUniversalIsometry ω r ξ hω (gnsVector ω) = ξ := by
  rw [gnsVector_eq_gnsClass, gnsUniversalIsometry_apply_gnsClass, map_one, one_apply_eq_self]

theorem gnsUniversalIsometry_intertwines (a : A) (v : (gnsRep ω).Space) :
    gnsUniversalIsometry ω r ξ hω ((gnsRep ω).rep a v) =
      r.rep a (gnsUniversalIsometry ω r ξ hω v) :=
  (gnsClass_denseRange ω).induction_on v (isClosed_eq (by fun_prop) (by fun_prop))
    fun b ↦ by simp [map_mul]

theorem gnsUniversalIsometry_adjoint_comp_self :
    (gnsUniversalIsometry ω r ξ hω).toContinuousLinearMap.adjoint.comp
        (gnsUniversalIsometry ω r ξ hω).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (gnsRep ω).Space :=
  linearIsometry_adjoint_comp_self _

/-- Any bounded intertwiner `L : gnsRep ω ⟶ r` sending `gnsVector ω` to `ξ` agrees with
`gnsUniversalIsometry ω r ξ hω`. -/
theorem repHom_eq_gnsUniversalIsometry (L : gnsRep ω ⟶ r) (hvec : L (gnsVector ω) = ξ) :
    L.toContinuousLinearMap = (gnsUniversalIsometry ω r ξ hω).toContinuousLinearMap := by
  ext v
  refine (gnsClass_denseRange ω).induction_on v (isClosed_eq L.toContinuousLinearMap.continuous
    (gnsUniversalIsometry ω r ξ hω).continuous) fun a ↦ ?_
  change L (gnsClass ω a) = gnsUniversalIsometry ω r ξ hω (gnsClass ω a)
  rw [gnsUniversalIsometry_apply_gnsClass, ← hvec,
    ← (ConcreteCategory.hom L).intertwines_apply a (gnsVector ω), gnsRep_apply_gnsVector]

end UniversalIsometry

section UniversalEquiv

variable (hcyc : DenseRange (fun a : A ↦ r.rep a ξ))
  (hω : ∀ a : A, ⟪ξ, r.rep a ξ⟫_ℂ = ω a)

/-- Given a cyclic vector representation `(r, ξ)` realizing `ω`, `gnsUniversalEquiv` is the
canonical unitary intertwiner `(gnsRep ω).Space ≃ₗᵢ[ℂ] r.Space` sending `[a]` to `r.rep a ξ`. -/
noncomputable def gnsUniversalEquiv : (gnsRep ω).Space ≃ₗᵢ[ℂ] r.Space :=
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  ω.toSpectralPLM.gnsEquiv r.rep.toNonUnitalStarAlgHom ξ hcyc hω

@[simp]
theorem gnsUniversalEquiv_apply_gnsClass (a : A) :
    gnsUniversalEquiv ω r ξ hcyc hω (gnsClass ω a) = r.rep a ξ := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  have h := ω.toSpectralPLM.gnsEquiv_apply_coe r.rep.toNonUnitalStarAlgHom ξ hcyc hω a
  change (ω.toSpectralPLM.gnsEquiv r.rep.toNonUnitalStarAlgHom ξ hcyc hω)
      (ω.toSpectralPLM.toGNS a) = r.rep a ξ
  rw [PositiveLinearMap.toGNS_apply]; exact h

theorem toLinearIsometry_gnsUniversalEquiv :
    (gnsUniversalEquiv ω r ξ hcyc hω).toLinearIsometry = gnsUniversalIsometry ω r ξ hω := by
  ext v
  refine (gnsClass_denseRange ω).induction_on v (isClosed_eq
    (gnsUniversalEquiv ω r ξ hcyc hω).continuous (gnsUniversalIsometry ω r ξ hω).continuous)
    fun a ↦ by simp

theorem gnsUniversalEquiv_apply_gnsVector :
    gnsUniversalEquiv ω r ξ hcyc hω (gnsVector ω) = ξ := by
  rw [gnsVector_eq_gnsClass, gnsUniversalEquiv_apply_gnsClass, map_one, one_apply_eq_self]

theorem gnsUniversalEquiv_intertwines (a : A) (v : (gnsRep ω).Space) :
    gnsUniversalEquiv ω r ξ hcyc hω ((gnsRep ω).rep a v) =
      r.rep a (gnsUniversalEquiv ω r ξ hcyc hω v) := by
  rw [← LinearIsometryEquiv.coe_toLinearIsometry, toLinearIsometry_gnsUniversalEquiv]
  exact gnsUniversalIsometry_intertwines ω r ξ hω a v

@[simp]
theorem gnsUniversalEquiv_symm_apply_rep (a : A) :
    (gnsUniversalEquiv ω r ξ hcyc hω).symm (r.rep a ξ) = gnsClass ω a :=
  (gnsUniversalEquiv ω r ξ hcyc hω).injective (by simp)

theorem gnsUniversalEquiv_symm_apply_self :
    (gnsUniversalEquiv ω r ξ hcyc hω).symm ξ = gnsVector ω :=
  (gnsUniversalEquiv ω r ξ hcyc hω).injective (by simp [gnsUniversalEquiv_apply_gnsVector])

theorem gnsUniversalEquiv_symm_intertwines (a : A) (w : r.Space) :
    (gnsUniversalEquiv ω r ξ hcyc hω).symm (r.rep a w) =
      (gnsRep ω).rep a ((gnsUniversalEquiv ω r ξ hcyc hω).symm w) :=
  (gnsUniversalEquiv ω r ξ hcyc hω).injective (by simp [gnsUniversalEquiv_intertwines])

/-- Uniqueness of the GNS unitary: agreement on GNS classes uniquely characterizes
`gnsUniversalEquiv`. -/
theorem gnsUniversalEquiv_unique (U : (gnsRep ω).Space ≃ₗᵢ[ℂ] r.Space)
    (hU : ∀ a : A, U (gnsClass ω a) = r.rep a ξ) :
    U = gnsUniversalEquiv ω r ξ hcyc hω := by
  ext v
  exact (gnsClass_denseRange ω).induction_on v
    (isClosed_eq U.continuous (gnsUniversalEquiv ω r ξ hcyc hω).continuous) fun a ↦ by simp [hU]

end UniversalEquiv

end UniversalProperty

/-! ### The GNS functor, intertwiners along morphisms, and oplax naturality -/

section GNSFunctorAndOplax

/-- Lift any map `F : X → C` out of a type `X` to a functor on its discrete category
`DiscreteLift X ⥤ C`. -/
@[expose]
def discreteLiftMapFunctor {X : Type u} {C : Type*} [Category C] (F : X → C) :
    DiscreteLift.{u} X ⥤ C where
  obj x := F x.as
  map {x y} h := eqToHom (congrArg F (DiscreteLift.eq_of_hom h))
  map_id _ := by rw [eqToHom_refl]
  map_comp _ _ := by rw [eqToHom_trans]

@[simp]
lemma discreteLiftMapFunctor_obj {X : Type u} {C : Type*} [Category C] (F : X → C)
    (x : DiscreteLift.{u} X) : (discreteLiftMapFunctor F).obj x = F x.as := rfl

lemma discreteLiftMapFunctor_map {X : Type u} {C : Type*} [Category C] (F : X → C)
    {x y : DiscreteLift.{u} X} (h : x ⟶ y) :
    (discreteLiftMapFunctor F).map h = eqToHom (congrArg F (DiscreteLift.eq_of_hom h)) := rfl

/-- For a fixed unital $C^*$-algebra `A`, the GNS construction defines a functor
`StatesCat A ⥤ RepObj A` sending each state `ω` to `gnsRep ω.as`. -/
@[expose]
noncomputable def gnsFunctor (A : Type u) [CStarAlgebra A] :
    StatesCat.{u} A ⥤ RepObj.{u} A :=
  discreteLiftMapFunctor gnsRep

lemma gnsFunctor_def (A : Type u) [CStarAlgebra A] :
    gnsFunctor A = discreteLiftMapFunctor gnsRep := rfl

@[simp]
lemma gnsFunctor_obj (A : Type u) [CStarAlgebra A] (ω : StatesCat.{u} A) :
    (gnsFunctor A).obj ω = gnsRep ω.as := rfl

lemma gnsFunctor_map (A : Type u) [CStarAlgebra A] {ω μ : StatesCat.{u} A} (h : ω ⟶ μ) :
    (gnsFunctor A).map h = eqToHom (congrArg gnsRep (DiscreteLift.eq_of_hom h)) := rfl

section PullbackIntertwiner

variable {A' A : Type u} [CStarAlgebra A'] [CStarAlgebra A]
  (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A)

private lemma gnsPullback_orbit_inner (a' : A') :
    ⟪gnsVector ω, ((repPullback f).obj (gnsRep ω)).rep a' (gnsVector ω)⟫_ℂ =
      (ω.pullback f) a' :=
  inner_gnsVector_gnsRep ω (f a')

private noncomputable def gnsIntertwinerIso :
    (gnsRep (ω.pullback f)).Space →ₗᵢ[ℂ] ((repPullback f).obj (gnsRep ω)).Space :=
  gnsUniversalIsometry (ω.pullback f) ((repPullback f).obj (gnsRep ω))
    (gnsVector ω) (gnsPullback_orbit_inner f ω)

/-- Given a unital $*$-algebra homomorphism $f : A' \to A$ and a state $\omega$ on $A$,
`gnsIntertwiner f ω` is the canonical isometric intertwiner
$\mathrm{GNS}_{A'}(\omega \circ f) \to \mathrm{Rep}(f)(\mathrm{GNS}_A(\omega))$
extending $[a'] \mapsto [f(a')]$. -/
noncomputable def gnsIntertwiner :
    gnsRep (ω.pullback f) ⟶ (repPullback f).obj (gnsRep ω) :=
  { toContinuousLinearMap := (gnsIntertwinerIso f ω).toContinuousLinearMap
    intertwines' := fun a' ↦ by
      ext v; exact gnsUniversalIsometry_intertwines _ _ _ (gnsPullback_orbit_inner f ω) a' v }

/-- Action of `gnsIntertwiner f ω` on GNS classes: $L_f([a']) = [f(a')]$. -/
@[simp↓]
theorem gnsIntertwiner_apply_gnsClass (a' : A') :
    gnsIntertwiner f ω (gnsClass (ω.pullback f) a') = gnsClass ω (f a') := by
  have h1 : gnsIntertwiner f ω (gnsClass (ω.pullback f) a') =
      ((repPullback f).obj (gnsRep ω)).rep a' (gnsVector ω) :=
    gnsUniversalIsometry_apply_gnsClass _ _ _ (gnsPullback_orbit_inner f ω) a'
  exact h1.trans (gnsRep_apply_gnsVector ω (f a'))

/-- Action of `gnsIntertwiner f ω` on the canonical GNS vector:
$L_f(\xi_{\omega \circ f}) = \xi_\omega$. -/
@[simp↓]
theorem gnsIntertwiner_apply_gnsVector :
    gnsIntertwiner f ω (gnsVector (ω.pullback f)) = gnsVector ω := by
  rw [gnsVector_eq_gnsClass, gnsIntertwiner_apply_gnsClass, map_one, gnsVector_eq_gnsClass]

/-- `gnsIntertwiner f ω` preserves Hilbert-space norms:
$\lVert L_f(v) \rVert = \lVert v \rVert$. -/
theorem norm_gnsIntertwiner_apply (v : (gnsRep (ω.pullback f)).Space) :
    ‖gnsIntertwiner f ω v‖ = ‖v‖ :=
  (gnsIntertwinerIso f ω).norm_map v

/-- `gnsIntertwiner f ω` is an isometry. -/
theorem gnsIntertwiner_isometry : Isometry (gnsIntertwiner f ω) :=
  AddMonoidHomClass.isometry_of_norm (ConcreteCategory.hom (gnsIntertwiner f ω))
    (norm_gnsIntertwiner_apply f ω)

/-- `gnsIntertwiner f ω` is an isometric linear operator satisfying $L_f^\dagger L_f = 1$. -/
theorem gnsIntertwiner_adjoint_comp_self :
    (gnsIntertwiner f ω).toContinuousLinearMap.adjoint.comp
        (gnsIntertwiner f ω).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (gnsRep (ω.pullback f)).Space :=
  gnsUniversalIsometry_adjoint_comp_self _ _ _ (gnsPullback_orbit_inner f ω)

/-- `gnsIntertwiner f ω` is injective. -/
theorem gnsIntertwiner_injective : Function.Injective (gnsIntertwiner f ω) :=
  (gnsIntertwiner_isometry f ω).injective

end PullbackIntertwiner

private lemma eqToHom_gnsRep_apply_gnsClass {A : Type u} [CStarAlgebra A]
    {ω₁ ω₂ : State.{u} A} (h : ω₁ = ω₂) (a : A) :
    (eqToHom (congrArg gnsRep h) : gnsRep ω₁ ⟶ gnsRep ω₂) (gnsClass ω₁ a) = gnsClass ω₂ a := by
  subst h; simp

private lemma eqToHom_repPullback_id_obj_symm_apply {A : Type u} [CStarAlgebra A]
    (r : RepObj.{u} A) (h : (repPullback (StarAlgHom.id ℂ A)).obj r = r) (x : r.Space) :
    (eqToHom h.symm : r ⟶ (repPullback (StarAlgHom.id ℂ A)).obj r) x = x := by
  cases r; rfl

private lemma eqToHom_repPullback_comp_obj_symm_apply {A'' A' A : Type u}
    [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) (r : RepObj.{u} A)
    (h : (repPullback (f.comp g)).obj r = (repPullback g).obj ((repPullback f).obj r))
    (x : r.Space) :
    (eqToHom h.symm :
      (repPullback g).obj ((repPullback f).obj r) ⟶ (repPullback (f.comp g)).obj r) x = x := by
  cases r; rfl

private lemma repHom_eq_of_denseRange {A : Type u} [CStarAlgebra A]
    (ω : State.{u} A) {r : RepObj.{u} A} {L₁ L₂ : gnsRep ω ⟶ r}
    (h : ∀ a : A, L₁ (gnsClass ω a) = L₂ (gnsClass ω a)) : L₁ = L₂ := by
  apply RepObj.hom_ext; ext v
  exact (gnsClass_denseRange ω).induction_on v
    (isClosed_eq L₁.toContinuousLinearMap.continuous L₂.toContinuousLinearMap.continuous) h

/-- Identity coherence for GNS intertwiners: `gnsIntertwiner (StarAlgHom.id ℂ A) ω` coincides
with the canonical `eqToHom` identification. -/
theorem gnsIntertwiner_id {A : Type u} [CStarAlgebra A] (ω : State.{u} A) :
    gnsIntertwiner (StarAlgHom.id ℂ A) ω =
      eqToHom (congrArg gnsRep (State.pullback_id ω)) ≫
        eqToHom (congrArg (fun F : RepObj.{u} A ⥤ RepObj.{u} A ↦ F.obj (gnsRep ω))
          (repPullback_id A)).symm := by
  refine repHom_eq_of_denseRange (ω.pullback (StarAlgHom.id ℂ A)) fun a ↦ ?_
  simp only [RepObj.comp_apply, gnsIntertwiner_apply_gnsClass, StarAlgHom.coe_id, id_eq]
  rw [eqToHom_gnsRep_apply_gnsClass (State.pullback_id ω) a]
  exact (eqToHom_repPullback_id_obj_symm_apply (gnsRep ω)
    (congrArg (fun F : RepObj.{u} A ⥤ RepObj.{u} A ↦ F.obj (gnsRep ω)) (repPullback_id A))
    (gnsClass ω a)).symm

/-- Composition coherence for GNS intertwiners: $L_{f \circ g} = L_f \circ L_g$ up to the
canonical `eqToHom` identifications. -/
theorem gnsIntertwiner_comp {A'' A' A : Type u}
    [CStarAlgebra A''] [CStarAlgebra A'] [CStarAlgebra A]
    (g : A'' →⋆ₐ[ℂ] A') (f : A' →⋆ₐ[ℂ] A) (ω : State.{u} A) :
    gnsIntertwiner (f.comp g) ω =
      eqToHom (congrArg gnsRep (State.pullback_comp f g ω)) ≫
        gnsIntertwiner g (ω.pullback f) ≫
        (repPullback g).map (gnsIntertwiner f ω) ≫
        eqToHom (congrArg (fun F : RepObj.{u} A ⥤ RepObj.{u} A'' ↦ F.obj (gnsRep ω))
          (repPullback_comp g f)).symm := by
  refine repHom_eq_of_denseRange (ω.pullback (f.comp g)) fun a'' ↦ ?_
  simp only [RepObj.comp_apply, gnsIntertwiner_apply_gnsClass, StarAlgHom.comp_apply]
  rw [eqToHom_gnsRep_apply_gnsClass (State.pullback_comp f g ω) a'',
    gnsIntertwiner_apply_gnsClass]
  rw [show ((repPullback g).map (gnsIntertwiner f ω)) (gnsClass (ω.pullback f) (g a'')) =
      gnsClass ω (f (g a'')) from gnsIntertwiner_apply_gnsClass f ω (g a'')]
  exact (eqToHom_repPullback_comp_obj_symm_apply g f (gnsRep ω)
    (congrArg (fun F : RepObj.{u} A ⥤ RepObj.{u} A'' ↦ F.obj (gnsRep ω))
      (repPullback_comp g f)) (gnsClass ω (f (g a'')))).symm

/-- For each morphism `f : A ⟶ A'` in `UnitalCStarAlgCatᵒᵖ`, `gnsNatTrans f` is the natural
transformation filling the GNS naturality square. -/
@[expose]
noncomputable def gnsNatTrans {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A') :
    (statesPrestack.map f).toFunctor ⋙ gnsFunctor A'.unop.Carrier ⟶
      gnsFunctor A.unop.Carrier ⋙ (repPrestack.map f).toFunctor where
  app ω := gnsIntertwiner f.unop ω.as
  naturality {ω μ} h := by
    obtain rfl : ω = μ := DiscreteLift.ext (DiscreteLift.eq_of_hom h)
    let F₁ := (statesPrestack.map f).toFunctor ⋙ gnsFunctor A'.unop.Carrier
    let F₂ := gnsFunctor A.unop.Carrier ⋙ (repPrestack.map f).toFunctor
    have h1 := (congrArg F₁.map (DiscreteLift.hom_eq : h = 𝟙 ω)).trans (F₁.map_id ω)
    have h2 := (congrArg F₂.map (DiscreteLift.hom_eq : h = 𝟙 ω)).trans (F₂.map_id ω)
    exact (congrArg (· ≫ gnsIntertwiner f.unop ω.as) h1).trans <| (Category.id_comp _).trans <|
      (Category.comp_id _).symm.trans (congrArg (gnsIntertwiner f.unop ω.as ≫ ·) h2).symm

@[simp]
lemma gnsNatTrans_app {A A' : UnitalCStarAlgCat.{u}ᵒᵖ} (f : A ⟶ A')
    (ω : StatesCat.{u} A.unop.Carrier) : (gnsNatTrans f).app ω = gnsIntertwiner f.unop ω.as := rfl

/-- The GNS construction as an oplax natural transformation
`statesPrestack.toOplaxFunctor' ⟶ repPrestack.toOplaxFunctor'` over `UnitalCStarAlgCatᵒᵖ`. -/
@[expose]
noncomputable def gnsOplaxTrans :
    statesPrestack.{u}.toOplaxFunctor' ⟶ repPrestack.{u}.toOplaxFunctor' :=
  mkOplaxTransToCat (fun A ↦ gnsFunctor A.unop.Carrier) (fun f ↦ gnsNatTrans f)
    (fun A ω ↦ by refine (gnsIntertwiner_id ω.as).trans ?_; rw [eqToHom_trans]; rfl)
    (fun {A A' A''} f g ω ↦ (gnsIntertwiner_comp g.unop f.unop ω.as).trans rfl)

@[simp]
lemma gnsOplaxTrans_app (A : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)) :
    gnsOplaxTrans.{u}.app A = (gnsFunctor A.as.unop.Carrier).toCatHom := rfl

@[simp]
lemma gnsOplaxTrans_naturality {A A' : LocallyDiscrete (UnitalCStarAlgCat.{u}ᵒᵖ)} (f : A ⟶ A') :
    gnsOplaxTrans.{u}.naturality f = (gnsNatTrans f.as).toCatHom₂ := rfl

end GNSFunctorAndOplax

/-! ### Same-algebra GNS intertwiners on `StatesWithMor` (Section 4) -/

section StatesWithMorIntertwiner

variable {A : Type u} [CStarAlgebra A] {ω μ : StatesWithMor.{u} A} (φ : ω ⟶ μ)

/-- Given a morphism `φ : ω ⟶ μ` in `StatesWithMor A` ($\mu \circ \varphi = \omega$),
`statesWithMorGnsIntertwiner φ` is the canonical isometric intertwiner
`gnsRep ω.as ⟶ (repPullback φ.1).obj (gnsRep μ.as)` (note the codomain carries $\pi_\mu \circ
\varphi$ rather than $\pi_\mu$ itself). -/
noncomputable def statesWithMorGnsIntertwiner :
    gnsRep ω.as ⟶ (repPullback φ.1).obj (gnsRep μ.as) :=
  eqToHom (congrArg gnsRep φ.2.symm) ≫ gnsIntertwiner φ.1 μ.as

lemma statesWithMorGnsIntertwiner_def :
    statesWithMorGnsIntertwiner φ =
      eqToHom (congrArg gnsRep φ.2.symm) ≫ gnsIntertwiner φ.1 μ.as := (rfl)

private lemma norm_eqToHom_gnsRep_apply {ω₁ ω₂ : State.{u} A} (h : ω₁ = ω₂)
    (v : (gnsRep ω₁).Space) :
    ‖(eqToHom (congrArg gnsRep h) : gnsRep ω₁ ⟶ gnsRep ω₂) v‖ = ‖v‖ := by
  subst h; simp

@[simp↓]
theorem statesWithMorGnsIntertwiner_apply_gnsClass (a : A) :
    statesWithMorGnsIntertwiner φ (gnsClass ω.as a) = gnsClass μ.as (φ.1 a) := by
  rw [statesWithMorGnsIntertwiner_def, RepObj.comp_apply,
    eqToHom_gnsRep_apply_gnsClass φ.2.symm, gnsIntertwiner_apply_gnsClass]

@[simp↓]
theorem statesWithMorGnsIntertwiner_apply_gnsVector :
    statesWithMorGnsIntertwiner φ (gnsVector ω.as) = gnsVector μ.as := by
  simpa only [gnsVector_eq_gnsClass, map_one] using statesWithMorGnsIntertwiner_apply_gnsClass φ 1

theorem norm_statesWithMorGnsIntertwiner_apply (v : (gnsRep ω.as).Space) :
    ‖statesWithMorGnsIntertwiner φ v‖ = ‖v‖ := by
  rw [statesWithMorGnsIntertwiner_def, RepObj.comp_apply, norm_gnsIntertwiner_apply,
    norm_eqToHom_gnsRep_apply φ.2.symm]

end StatesWithMorIntertwiner

end Papers.arxiv_1609_08975
