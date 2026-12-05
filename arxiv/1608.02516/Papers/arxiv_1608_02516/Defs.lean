module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fortuné Massamba, Samuel Ssekajja, "Higher
   order mean curvatures of SAC half-lightlike submanifolds of indefinite almost contact
   manifolds", arXiv:1608.02516, https://arxiv.org/abs/1608.02516. Original paper copyright (c)
   2016 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.IndefiniteAlmostContact
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeIdentities

/-!
# Screen Almost Conformal (SAC) Half-Lightlike Submanifolds of Indefinite Almost Contact Manifolds

This module formalizes the Section 2 definitions and fundamental shape-operator equivalences for
screen almost conformal (SAC) and screen almost homothetic half-lightlike submanifolds of an
indefinite almost contact metric manifold $(N, \overline{\phi}, \xi, \eta, \overline{g})$ from
Massamba–Ssekajja (`arXiv:1608.02516v1`):

- `IsScreenAlmostConformal`: smooth non-vanishing conformal factor $\varphi : M \to \mathbb{R}$ and
  tangential characteristic vector field $\xi \circ \iota = d\iota(\xi_T)$ satisfying Eq. `(2.27)`
  ($A_N = \varphi A_E^* + \lambda \otimes \xi_T$) and equivalently Eq. `(2.28)`.
- `IsScreenAlmostHomothetic`: specialization where $\varphi$ is a nonzero constant.
- `shapeN_eq_iff_secondFFC_of_isMetricCompatible` (`(2.27) ↔ (2.28) ∧ (a = 0)`),
  `IsReebTangent.reebB_eq_zero`, `IsReebTangent.reebE_eq_zero`,
  `IsReebTangent.ambientTanProj_xi_eq`, `reebA_eq_zero_of_shapeN_eq_of_isMetricCompatible`
  (Eq. `(2.27)` under a metric connection, `main.tex:200`, $\Rightarrow \xi \in \Gamma(S(TM))$),
  `secondFFC_eq_iff_sub_reebA_of_ssnm` (`(2.28) ↔ (2.29)`),
  `IsScreenAlmostConformal.inducedMetric_shapeN_symm`,
  `IsScreenAlmostConformal.shapeN_eq_smul_shapeEStar_of_reeb_in_screen`.

All declarations are strictly in `namespace Papers.arxiv_1608_02516` under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1608_02516

section CoreSAC
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

/-- Tangential ambient characteristic vector field $\xi \in \Gamma(TM)$ (`∃ ξ_T, dι ξ_T = ξ ∘ ι`),
canonically realized as `H.ambientTanProj x (SAmb.ξ (H.imm x))`. -/
def IsReebTangent (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb) : Prop :=
  ∀ x : M, ∃ v : TangentSpace I x, mfderiv I J H.imm x v = SAmb.ξ (H.imm x)

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Unapplied definition of `IsReebTangent`. -/
theorem isReebTangent_def (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb) :
    IsReebTangent H SAmb ↔
      ∀ x : M, ∃ v : TangentSpace I x, mfderiv I J H.imm x v = SAmb.ξ (H.imm x) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Canonical preimage formula for `IsReebTangent`: $d\iota_x(\Pi_x(\xi_{\iota(x)})) =
\xi_{\iota(x)}$. -/
@[simp, grind =] theorem isReebTangent_iff (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb) :
    IsReebTangent H SAmb ↔
      ∀ x : M, mfderiv I J H.imm x (H.ambientTanProj x (SAmb.ξ (H.imm x))) =
        SAmb.ξ (H.imm x) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ⟨H.ambientTanProj x (SAmb.ξ (H.imm x)), h x⟩⟩
  obtain ⟨v, hv⟩ := h x
  rw [← hv, H.ambientTanProj_mfderiv]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pointwise evaluation of `IsReebTangent`. -/
theorem IsReebTangent.mfderiv_ambientTanProj {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    mfderiv I J H.imm x (H.ambientTanProj x (SAmb.ξ (H.imm x))) = SAmb.ξ (H.imm x) :=
  (isReebTangent_iff H SAmb).mp hTan x

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- When $\xi$ is tangent to $M$, its radical and screen-transversal Reeb coefficients vanish:
$b(x) = \eta(d\iota_x E_x) = 0$ and $e(x) = \varepsilon\,\eta(W_x) = 0$ (Eq. `(2.10)`). -/
@[simp] theorem IsReebTangent.reebB_eq_zero {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    H.reebB SAmb x = 0 := by
  obtain ⟨v, hv⟩ := hTan x
  rw [H.reebB_apply, ← SAmb.apply_ξ_right, ← hv]
  exact H.apply_radSec_mfderiv x v

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- When $\xi$ is tangent to $M$, $e(x) = \varepsilon\,\eta(W_x) = 0$ (Eq. `(2.10)`). -/
@[simp] theorem IsReebTangent.reebE_eq_zero {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    H.reebE SAmb x = 0 := by
  obtain ⟨v, hv⟩ := hTan x
  rw [H.reebE_apply, ← SAmb.apply_ξ_right, ← hv, H.apply_screenTransSec_mfderiv, mul_zero]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- When $\xi$ is tangent to $M$, $\eta(W_x) = 0$. -/
@[simp] theorem IsReebTangent.eta_screenTransSec_eq_zero {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    SAmb.η (H.imm x) (H.screenTransSec x) = 0 := by
  have h0 := hTan.reebE_eq_zero x
  rw [H.reebE_apply, mul_eq_zero] at h0
  exact h0.resolve_left H.screenTransSign_ne_zero

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- When $\xi$ is tangent to $M$, $\Pi_x(\xi_{\iota(x)}) = \xi_S(x) + a(x) E_x$
(`xi ∈ Γ(TM)`, Section 2). -/
theorem IsReebTangent.ambientTanProj_xi_eq {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    H.ambientTanProj x (SAmb.ξ (H.imm x)) =
      H.reebScreen SAmb x + H.reebA SAmb x • H.radSec x := by
  refine H.mfderiv_injective x ?_
  rw [hTan.mfderiv_ambientTanProj x, map_add, map_smul]
  have hdec := H.reeb_decomp_eq SAmb x
  rw [hTan.reebB_eq_zero x, hTan.reebE_eq_zero x, zero_smul, zero_smul, add_zero, add_zero] at hdec
  exact hdec

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Radical dual pairing of the tangential Reeb vector: $\lambda_x(\Pi_x \xi_{\iota(x)}) = a(x)$.
-/
theorem IsReebTangent.radForm_ambientTanProj_xi {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M) :
    H.radForm x (H.ambientTanProj x (SAmb.ξ (H.imm x))) = H.reebA SAmb x := by
  rw [hTan.ambientTanProj_xi_eq x, map_add, map_smul, H.radForm_reebScreen, H.radForm_radSec,
    smul_eq_mul, mul_one, zero_add]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Screen projection of the tangential Reeb vector: $P_x(\Pi_x \xi_{\iota(x)}) = \xi_S(x)$. -/
theorem IsReebTangent.screenProj_ambientTanProj_xi
    {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (_hTan : IsReebTangent H SAmb) (x : M) :
    H.screenProj x (H.ambientTanProj x (SAmb.ξ (H.imm x))) = H.reebScreen SAmb x :=
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pullback metric pairing with the tangential Reeb vector field:
$g_x(u, \Pi_x(\xi_{\iota(x)})) = \eta_{\iota(x)}(d\iota_x u)$ when $\xi \in \Gamma(TM)$. -/
theorem IsReebTangent.inducedMetric_ambientTanProj_xi {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) (x : M)
    (u : TangentSpace I x) :
    H.inducedMetric x u (H.ambientTanProj x (SAmb.ξ (H.imm x))) =
      SAmb.η (H.imm x) (mfderiv I J H.imm x u) := by
  rw [H.inducedMetric_apply, hTan.mfderiv_ambientTanProj x, SAmb.apply_ξ_right]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Screen-distribution membership $\xi \in \Gamma(S(TM))$ for a tangential Reeb vector field is
equivalent to $a(x) = 0$ everywhere. -/
theorem isReebInScreen_iff_reebA_eq_zero {H : HalfLightlikeSubmanifold I M J N gAmb}
    {SAmb : IndefiniteAlmostContactMetric J N gAmb} (hTan : IsReebTangent H SAmb) :
    (∀ x : M, H.screenProj x (H.ambientTanProj x (SAmb.ξ (H.imm x))) =
      H.ambientTanProj x (SAmb.ξ (H.imm x))) ↔ ∀ x : M, H.reebA SAmb x = 0 := by
  refine forall_congr' fun x ↦ ?_
  rw [hTan.screenProj_ambientTanProj_xi x, hTan.ambientTanProj_xi_eq x, eq_comm,
    add_eq_left, smul_eq_zero]
  exact or_iff_left (H.radSec_ne_zero x)

/-- **Screen Almost Conformal (SAC) half-lightlike submanifold** with smooth non-vanishing conformal
factor $\varphi : M \to \mathbb{R}$ (`arXiv:1608.02516`, Eq. `(2.28)`):
$\xi$ is tangent to $M$, $\varphi$ is smooth and nowhere vanishing on $M$, and
$C_x(u, P_x v) = \varphi(x) B_x(u, v) + \lambda_x(u)\,\eta(d\iota_x P_x v)$ for all $u, v$.
Under a metric-compatible connection with $a = 0$ this is equivalent to `(2.27)`
($A_N u = \varphi A_E^* u + \lambda(u)\xi_T$); under a semi-symmetric non-metric connection it is
equivalent to `(2.29)` ($A_N u = \varphi A_E^* u - a(x) u$). -/
structure IsScreenAlmostConformal (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (φ : M → ℝ) : Prop where
  /-- The ambient Reeb vector field $\xi$ is tangent to $M$. -/
  reebTangent : IsReebTangent H SAmb
  /-- Smoothness of the conformal scale function $\varphi$. -/
  contMDiff_phi : ContMDiff I 𝓘(ℝ) ∞ φ
  /-- Nowhere-vanishing condition $\varphi(x) \neq 0$ on $M$. -/
  phi_ne_zero : ∀ x : M, φ x ≠ 0
  /-- Defining SAC equation `(2.28)`:
  $C_x(u, P_x v) = \varphi(x) B_x(u, v) + \lambda_x(u)\,\eta_{\iota(x)}(d\iota_x P_x v)$. -/
  secondFFC_eq : ∀ (x : M) (u v : TangentSpace I x),
    H.screenSecondFFC covAmb x u (H.screenProj x v) =
      φ x * H.secondFFB covAmb x u v +
        H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v))

omit [T2Space M] in
/-- Unapplied definition equivalence for `IsScreenAlmostConformal`. -/
theorem isScreenAlmostConformal_def (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (φ : M → ℝ) :
    IsScreenAlmostConformal H SAmb covAmb φ ↔
      IsReebTangent H SAmb ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ x : M, φ x ≠ 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          H.screenSecondFFC covAmb x u (H.screenProj x v) =
            φ x * H.secondFFB covAmb x u v +
              H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v)) :=
  ⟨fun h ↦ ⟨h.reebTangent, h.contMDiff_phi, h.phi_ne_zero, h.secondFFC_eq⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Screen almost homothetic half-lightlike submanifold** (`arXiv:1608.02516`, Section 2):
a SAC half-lightlike submanifold whose conformal factor $\varphi = c \neq 0$ is constant. -/
structure IsScreenAlmostHomothetic (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (c : ℝ) : Prop where
  /-- Underlying SAC property with constant conformal function `fun _ ↦ c`. -/
  isSAC : IsScreenAlmostConformal H SAmb covAmb (fun _ ↦ c)

omit [T2Space M] in
/-- Unapplied characterization of `IsScreenAlmostHomothetic`. -/
@[simp, grind =] theorem isScreenAlmostHomothetic_iff (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (c : ℝ) :
    IsScreenAlmostHomothetic H SAmb covAmb c ↔
      IsScreenAlmostConformal H SAmb covAmb (fun _ ↦ c) :=
  ⟨fun h ↦ h.isSAC, fun h ↦ ⟨h⟩⟩

/-- **Metric-connection SAC restriction (`Section 2`, paragraph before Ex. 2.1)**: if `covAmb` is
$\overline{g}$-compatible and $A_N u = \varphi(x) A_E^* u + \lambda_x(u)\,\xi_T(x)$ (Eq. `(2.27)`),
then $\lambda_x(A_N u) = 0$ forces $a(x) = 0$, i.e. $\xi \in \Gamma(S(TM))$. -/
theorem reebA_eq_zero_of_shapeN_eq_of_isMetricCompatible
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb) (hTan : IsReebTangent H SAmb) (φ : M → ℝ)
    (hShape : ∀ (x : M) (u : TangentSpace I x),
      H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u +
        H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))) (x : M) :
    H.reebA SAmb x = 0 := by
  have h := congrArg (H.radForm x) (hShape x (H.radSec x))
  rw [H.radForm_shapeN_of_isMetricCompatible hMC x (H.radSec x), map_add, map_smul, map_smul,
    H.radForm_shapeEStar, H.radForm_radSec, hTan.radForm_ambientTanProj_xi x,
    smul_eq_mul, smul_eq_mul, mul_zero, one_mul, zero_add] at h
  exact h.symm

/-- **Equivalence `(2.27) ↔ (2.28) ∧ (a = 0)` for metric-compatible ambient connections**:
under `IsReebTangent` and `gAmb.IsMetricCompatible covAmb`, Eq. `(2.27)` holds iff
$a = 0$ and Eq. `(2.28)` holds (Section 2, `main.tex:200`, unnumbered). -/
theorem shapeN_eq_iff_secondFFC_of_isMetricCompatible
    (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hMC : gAmb.IsMetricCompatible covAmb)
    (hTan : IsReebTangent H SAmb) (φ : M → ℝ) :
    (∀ (x : M) (u : TangentSpace I x),
      H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u +
        H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))) ↔
      (∀ x : M, H.reebA SAmb x = 0) ∧
        ∀ (x : M) (u v : TangentSpace I x),
          H.screenSecondFFC covAmb x u (H.screenProj x v) =
            φ x * H.secondFFB covAmb x u v +
              H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v)) := by
  constructor
  · intro hSAC
    refine ⟨reebA_eq_zero_of_shapeN_eq_of_isMetricCompatible hMC hTan φ hSAC, fun x u v ↦ ?_⟩
    have hpair := congrArg (fun w ↦ H.inducedMetric x w (H.screenProj x v)) (hSAC x u)
    rw [H.inducedMetric_shapeN_screenProj_of_isMetricCompatible hMC x u v,
      map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      H.inducedMetric_screenProj_right, H.inducedMetric_shapeEStar_of_isMetricCompatible hMC,
      H.inducedMetric_comm x _ (H.screenProj x v),
      hTan.inducedMetric_ambientTanProj_xi x (H.screenProj x v)] at hpair
    exact hpair
  · rintro ⟨hA, hC⟩ x u
    have hrad : H.radForm x (H.shapeN covAmb x u) =
        H.radForm x (φ x • H.shapeEStar covAmb x u +
          H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))) := by
      rw [H.radForm_shapeN_of_isMetricCompatible hMC x u, map_add, map_smul, map_smul,
        H.radForm_shapeEStar, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        hTan.radForm_ambientTanProj_xi x, hA x, mul_zero]
    have hscr : H.screenProj x (H.shapeN covAmb x u) =
        H.screenProj x (φ x • H.shapeEStar covAmb x u +
          H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))) := by
      let d : TangentSpace I x := H.screenProj x (H.shapeN covAmb x u -
        (φ x • H.shapeEStar covAmb x u +
          H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))))
      have hd_orth : ∀ w : TangentSpace I x, H.screenRadMetric x d w = 0 := by
        intro w
        dsimp only [d]
        rw [H.screenRadMetric_screenProj_left, map_sub, sub_apply,
          ← H.inducedMetric_screenProj_right x (H.shapeN covAmb x u) w,
          H.inducedMetric_shapeN_screenProj_of_isMetricCompatible hMC x u w,
          map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          H.inducedMetric_shapeEStar_of_isMetricCompatible hMC,
          ← H.inducedMetric_screenProj_right x (H.ambientTanProj x (SAmb.ξ (H.imm x))) w,
          H.inducedMetric_comm x _ (H.screenProj x w),
          hTan.inducedMetric_ambientTanProj_xi x (H.screenProj x w), hC x u w]
        ring
      have hd0 : d = 0 := (H.screenRadMetric.nondegenerate x).1 d hd_orth
      have hd' : H.screenProj x (H.shapeN covAmb x u) -
          H.screenProj x (φ x • H.shapeEStar covAmb x u +
            H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x))) = 0 := by
        simpa only [d, map_sub] using hd0
      exact sub_eq_zero.mp hd'
    rw [H.eq_screenProj_add_radForm_smul x (H.shapeN covAmb x u), hscr, hrad,
      ← H.eq_screenProj_add_radForm_smul x]

/-- In the metric-compatible case with $\xi \in \Gamma(S(TM))$ (`a = 0`), a SAC half-lightlike
submanifold satisfies Eq. `(2.27)`: $A_N u = \varphi(x) A_E^* u + \lambda_x(u)\,\xi_T(x)$. -/
theorem IsScreenAlmostConformal.shapeN_eq_of_isMetricCompatible
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    {φ : M → ℝ} (hMC : gAmb.IsMetricCompatible covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (hA : ∀ x : M, H.reebA SAmb x = 0)
    (x : M) (u : TangentSpace I x) :
    H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u +
      H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x)) :=
  ((shapeN_eq_iff_secondFFC_of_isMetricCompatible H SAmb hMC hSAC.reebTangent φ).mpr
    ⟨hA, hSAC.secondFFC_eq⟩) x u

/-- **Incompatibility of `(2.27)` and `(2.28)` under SSNM** (`Section 2`, discrepancy between
Eq. `(2.27)` and Eq. `(2.28)`): under a semi-symmetric non-metric ambient connection and
`IsReebTangent`, Eq. `(2.27)` ($A_N u = \varphi A_E^* u + \lambda(u)\xi_T$) and Eq. `(2.28)`
($C(u, P v) = \varphi B(u, v) + \lambda(u)\eta(d\iota P v)$) cannot both hold at any point
$x \in M$. Indeed, comparing radial components forces $a(x) = 0$, whereupon evaluating
$g(A_N E_x, P_x \xi_T)$ yields $1 = 0$. -/
theorem not_shapeN_eq_add_and_secondFFC_of_ssnm
    (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb) (hTan : IsReebTangent H SAmb)
    (φ : M → ℝ) (x : M)
    (h24 : ∀ u : TangentSpace I x,
      H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u +
        H.radForm x u • H.ambientTanProj x (SAmb.ξ (H.imm x)))
    (h25 : ∀ u v : TangentSpace I x,
      H.screenSecondFFC covAmb x u (H.screenProj x v) =
        φ x * H.secondFFB covAmb x u v +
          H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v))) :
    False := by
  have ha0 : H.reebA SAmb x = 0 := by
    have hrad := congrArg (H.radForm x) (h24 (H.radSec x))
    rw [H.radForm_shapeN_of_ssnm hSSNM x (H.radSec x), map_add, map_smul, map_smul,
      H.radForm_shapeEStar, H.radForm_radSec, hTan.radForm_ambientTanProj_xi x,
      smul_eq_mul, smul_eq_mul, mul_zero, one_mul, zero_add] at hrad
    linarith
  have hξ : SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x (H.reebScreen SAmb x))) = 1 := by
    have hξ_eq : mfderiv I J H.imm x (H.reebScreen SAmb x) = SAmb.ξ (H.imm x) := by
      have hT := hTan.ambientTanProj_xi_eq x
      rw [ha0, zero_smul, add_zero] at hT
      have hmf := hTan.mfderiv_ambientTanProj x
      rwa [hT] at hmf
    rw [H.screenProj_reebScreen, hξ_eq, SAmb.η_ξ]
  have hg1 : H.inducedMetric x (H.shapeN covAmb x (H.radSec x))
      (H.screenProj x (H.reebScreen SAmb x)) = 1 := by
    have hp := congrArg (fun w ↦ H.inducedMetric x (H.screenProj x (H.reebScreen SAmb x)) w)
      (h24 (H.radSec x))
    rw [map_add, map_smul, map_smul, H.shapeEStar_radSec_of_ssnm hSSNM x, map_zero,
      smul_zero, zero_add, H.radForm_radSec, one_smul,
      hTan.inducedMetric_ambientTanProj_xi x (H.screenProj x (H.reebScreen SAmb x)), hξ] at hp
    rwa [H.inducedMetric_comm]
  have hg0 : H.inducedMetric x (H.shapeN covAmb x (H.radSec x))
      (H.screenProj x (H.reebScreen SAmb x)) = 0 := by
    rw [H.inducedMetric_shapeN_screenProj_of_ssnm hSSNM x (H.radSec x) (H.reebScreen SAmb x),
      h25 (H.radSec x) (H.reebScreen SAmb x), H.secondFFB_radSec_left_of_ssnm hSSNM, mul_zero,
      zero_add, ha0, zero_mul, sub_zero, H.radForm_radSec, one_mul, sub_self]
  linarith

/-- **Equivalence `(2.28) ↔ (2.29)` under an SSNM ambient connection**:
for any half-lightlike submanifold with `IsReebTangent` ($b = 0$) and SSNM ambient connection
`covAmb`, the screen second fundamental form relation `(2.28)` holds iff Eq. `(2.29)` holds:
$A_N u = \varphi(x) A_E^* u - a(x)\,u$ for all $x \in M$, $u \in T_x M$. -/
theorem secondFFC_eq_iff_sub_reebA_of_ssnm
    (H : HalfLightlikeSubmanifold I M J N gAmb)
    (SAmb : IndefiniteAlmostContactMetric J N gAmb)
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hTan : IsReebTangent H SAmb) (φ : M → ℝ) :
    (∀ (x : M) (u v : TangentSpace I x),
      H.screenSecondFFC covAmb x u (H.screenProj x v) =
        φ x * H.secondFFB covAmb x u v +
          H.radForm x u * SAmb.η (H.imm x) (mfderiv I J H.imm x (H.screenProj x v))) ↔
      ∀ (x : M) (u : TangentSpace I x),
        H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u := by
  have hb0 : ∀ x, H.reebB SAmb x = 0 := hTan.reebB_eq_zero
  constructor
  · intro hC x u
    have hrad : H.radForm x (H.shapeN covAmb x u) =
        H.radForm x (φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u) := by
      rw [H.radForm_shapeN_of_ssnm hSSNM x u, map_sub, map_smul, map_smul,
        H.radForm_shapeEStar, smul_eq_mul, smul_eq_mul, mul_zero, zero_sub]
      ring
    have hscr : H.screenProj x (H.shapeN covAmb x u) =
        H.screenProj x (φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u) := by
      let d : TangentSpace I x := H.screenProj x (H.shapeN covAmb x u -
        (φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u))
      have hd_orth : ∀ w : TangentSpace I x, H.screenRadMetric x d w = 0 := by
        intro w
        dsimp only [d]
        rw [H.screenRadMetric_screenProj_left, map_sub, sub_apply,
          ← H.inducedMetric_screenProj_right x (H.shapeN covAmb x u) w,
          H.inducedMetric_shapeN_screenProj_of_ssnm hSSNM x u w,
          map_sub, map_smul, map_smul, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          H.inducedMetric_shapeEStar_of_ssnm hSSNM, hb0 x, zero_mul, sub_zero,
          ← H.inducedMetric_screenProj_right x u w, hC x u w]
        ring
      have hd0 : d = 0 := (H.screenRadMetric.nondegenerate x).1 d hd_orth
      have hd' : H.screenProj x (H.shapeN covAmb x u) -
          H.screenProj x (φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u) = 0 := by
        simpa only [d, map_sub] using hd0
      exact sub_eq_zero.mp hd'
    rw [H.eq_screenProj_add_radForm_smul x (H.shapeN covAmb x u), hscr, hrad,
      ← H.eq_screenProj_add_radForm_smul x]
  · intro hSub x u v
    have hpair := congrArg (fun w ↦ H.inducedMetric x w (H.screenProj x v)) (hSub x u)
    rw [H.inducedMetric_shapeN_screenProj_of_ssnm hSSNM x u v, map_sub, map_smul, map_smul,
      sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      H.inducedMetric_screenProj_right, H.inducedMetric_screenProj_right,
      H.inducedMetric_shapeEStar_of_ssnm hSSNM, hb0 x, zero_mul, sub_zero] at hpair
    linarith

/-- Pointwise formula Eq. `(2.29)`: for any SAC half-lightlike submanifold under a semi-symmetric
non-metric connection, $A_N u = \varphi(x) A_E^* u - a(x) u$. -/
theorem IsScreenAlmostConformal.shapeN_eq_sub_reebA
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (u : TangentSpace I x) :
    H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u - H.reebA SAmb x • u :=
  ((secondFFC_eq_iff_sub_reebA_of_ssnm H SAmb hSSNM hSAC.reebTangent φ).mp hSAC.secondFFC_eq) x u

/-- Radical evaluation of `shapeN` on a SAC half-lightlike submanifold under SSNM:
$A_N E_x = -a(x) E_x$ (so $E_x$ is an eigenvector of $A_N$ with eigenvalue $-a(x)$). -/
theorem IsScreenAlmostConformal.shapeN_radSec
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) :
    H.shapeN covAmb x (H.radSec x) = -H.reebA SAmb x • H.radSec x := by
  rw [hSAC.shapeN_eq_sub_reebA hSSNM x (H.radSec x),
    H.shapeEStar_radSec_of_ssnm hSSNM x, smul_zero, zero_sub, neg_smul]

/-- **Self-adjointness of `shapeN`** on `TM` with respect to `H.inducedMetric x` for any SAC
half-lightlike submanifold under a semi-symmetric non-metric connection (`Section 2`/`Section 3`).
-/
theorem IsScreenAlmostConformal.inducedMetric_shapeN_symm
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ) (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.shapeN covAmb x u) v = H.inducedMetric x u (H.shapeN covAmb x v) := by
  rw [hSAC.shapeN_eq_sub_reebA hSSNM x u, hSAC.shapeN_eq_sub_reebA hSSNM x v]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    H.inducedMetric_shapeEStar_symm_of_ssnm hSSNM x u v, H.inducedMetric_comm x u v]

/-- **Screen-conformal specialization (`Section 2`, end)**: if $M$ is a SAC half-lightlike
submanifold under an SSNM connection and $\xi \in \Gamma(S(TM))$ everywhere, then $a = 0$ and
$A_N = \varphi A_E^*$ (`screen conformal`). -/
theorem IsScreenAlmostConformal.shapeN_eq_smul_shapeEStar_of_reeb_in_screen
    {H : HalfLightlikeSubmanifold I M J N gAmb} {SAmb : IndefiniteAlmostContactMetric J N gAmb}
    {covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
    {φ : M → ℝ} (hSSNM : SAmb.IsSemiSymmetricNonMetricConn covAmb)
    (hSAC : IsScreenAlmostConformal H SAmb covAmb φ)
    (hScr : ∀ x : M, H.screenProj x (H.ambientTanProj x (SAmb.ξ (H.imm x))) =
      H.ambientTanProj x (SAmb.ξ (H.imm x))) (x : M) (u : TangentSpace I x) :
    H.shapeN covAmb x u = φ x • H.shapeEStar covAmb x u := by
  have hA := (isReebInScreen_iff_reebA_eq_zero hSAC.reebTangent).mp hScr x
  rw [hSAC.shapeN_eq_sub_reebA hSSNM x u, hA, zero_smul, sub_zero]

end CoreSAC

end Papers.arxiv_1608_02516
