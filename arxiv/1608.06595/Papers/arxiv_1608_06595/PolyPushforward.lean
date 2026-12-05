module

public import Papers.arxiv_1608_06595.PolynomialMaps

/-!
# Induced Maps on Polynomial Spaces

This module formalizes Section 7 of Scot Adams,
*Local freeness in frame bundle prolongations of $C^\infty$ actions*
(`arXiv:1608.06595`, May 24, 2017 revision):

- `Papers.arxiv_1608_06595.polyPushforward`: the induced polynomial pushforward
  $\omega_*(P) = \mathrm{Tay}_0^j(\omega \circ P)$.
- `Papers.arxiv_1608_06595.contDiffOn_polyPushforward`: smoothness of $\omega_*$ on
  $\{P \mid P(0) \in U\}$.
- `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero` (Lemma 7.1):
  if $f \sim 0 \, [[i + j, Q(0)]]$, then $f_* \sim 0 \, [[i, Q]]$.
- `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero_iff`
  (Lemma 7.2):
  $f \sim 0 \, [[i + j, 0]] \iff f_* \sim 0 \, [[i, \mathrm{id}]]$.

## Main declarations

- `Papers.arxiv_1608_06595.polyPushforward`
- `Papers.arxiv_1608_06595.polyPushforward_def`
- `Papers.arxiv_1608_06595.polyPushforward_zero`
- `Papers.arxiv_1608_06595.polyPushforward_add`
- `Papers.arxiv_1608_06595.polyPushforward_sub`
- `Papers.arxiv_1608_06595.polyPushforward_id`
- `Papers.arxiv_1608_06595.polyPushforward_eq_polyComp_taylorPolyMap`
- `Papers.arxiv_1608_06595.contDiffOn_polyPushforward`
- `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero`
- `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero_iff`

## Source correspondence

- `main.tex` (`arXiv:1608.06595`, May 24, 2017 revision):
  - Section 7 (lines 772–968):
    - Lemma 7.1: `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero`.
    - Lemma 7.2:
      `Papers.arxiv_1608_06595.agreeToOrder_polyPushforward_zero_iff`.

-/

public section

namespace Papers.arxiv_1608_06595

open Filter Function Set Topology
open scoped ContDiff BigOperators

section PolyPushforward

variable {d : ℕ}

/-- The induced polynomial pushforward `ψ_*(P) = Tay_0^j(ψ ∘ P)` of a map
`ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def polyPushforward (j : ℕ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) : PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
  taylorPolyMap j (ψ ∘ P.eval) 0

theorem polyPushforward_def (j : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : PolyMap d j (EuclideanSpace ℝ (Fin d))) :
    polyPushforward j ψ P = taylorPolyMap j (ψ ∘ P.eval) 0 := rfl

@[simp] theorem polyPushforward_zero (j : ℕ) : polyPushforward (d := d) j 0 = 0 := by
  funext P; ext α; simp [polyPushforward_def, Function.comp_def]

theorem polyPushforward_add (j : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))}
    (hψ₁ : ContDiffAt ℝ j ψ₁ (P.eval 0)) (hψ₂ : ContDiffAt ℝ j ψ₂ (P.eval 0)) :
    polyPushforward j (ψ₁ + ψ₂) P = polyPushforward j ψ₁ P + polyPushforward j ψ₂ P :=
  taylorPolyMap_add j (hψ₁.comp 0 (P.contDiff.contDiffAt.of_le (by simp)))
    (hψ₂.comp 0 (P.contDiff.contDiffAt.of_le (by simp)))

theorem polyPushforward_sub (j : ℕ)
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))}
    (hψ₁ : ContDiffAt ℝ j ψ₁ (P.eval 0)) (hψ₂ : ContDiffAt ℝ j ψ₂ (P.eval 0)) :
    polyPushforward j (ψ₁ - ψ₂) P = polyPushforward j ψ₁ P - polyPushforward j ψ₂ P :=
  taylorPolyMap_sub j (hψ₁.comp 0 (P.contDiff.contDiffAt.of_le (by simp)))
    (hψ₂.comp 0 (P.contDiff.contDiffAt.of_le (by simp)))

@[simp] theorem polyPushforward_id (j : ℕ) : polyPushforward (d := d) j _root_.id = _root_.id := by
  funext P; simp [polyPushforward_def]

/-- Factorization of `polyPushforward j ψ` through `polyComp` and `taylorPolyMap j ψ`:
for `P` with `ψ` being `C^j` at `P.eval 0`, `ψ_*(P) = polyComp (taylorPolyMap j ψ (P.eval 0)) P`. -/
theorem polyPushforward_eq_polyComp_taylorPolyMap {j : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : PolyMap d j (EuclideanSpace ℝ (Fin d))} (hψ : ContDiffAt ℝ j ψ (P.eval 0)) :
    polyPushforward j ψ P = PolyMap.polyComp (taylorPolyMap j ψ (P.eval 0)) P := by
  rw [polyPushforward_def, PolyMap.polyComp_def]
  have hcomp := AgreeToOrderEuclid.comp_right (P.contDiff.contDiffAt.of_le (by simp))
    hψ ((taylorPolyMap j ψ (P.eval 0)).contDiff.contDiffAt.of_le (by simp))
    (taylorPolyMap_agreeToOrder j hψ).symm
  exact taylorPolyMap_congr_of_agreeToOrder j
    (hψ.comp 0 (P.contDiff.contDiffAt.of_le (by simp)))
    (((taylorPolyMap j ψ (P.eval 0)).contDiff.comp P.contDiff).contDiffAt.of_le (by simp)) hcomp

/-- Smoothness of the induced polynomial pushforward `ψ_*` on `{P | P.eval 0 ∈ U}`. -/
theorem contDiffOn_polyPushforward (j : ℕ)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hψ : ContDiffOn ℝ ∞ ψ U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (polyPushforward j ψ)
      { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) | P.eval 0 ∈ U } := by
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  let S : Set V := { P : V | P.eval 0 ∈ U }
  let ζ : V →L[ℝ] EuclideanSpace ℝ (Fin d) := PolyMap.evalCLM (W := EuclideanSpace ℝ (Fin d)) 0
  have hmaps : Set.MapsTo (⇑ζ) S U := fun P hP ↦ by rw [PolyMap.evalCLM_apply]; exact hP
  have hcomp_cd : ContDiffOn ℝ ∞ (fun P : V ↦ taylorPolyMap j ψ (P.eval 0)) S :=
    ((contDiffOn_taylorPolyMap j hψ hU).comp ζ.contDiff.contDiffOn hmaps).congr fun P _ ↦ by
      change taylorPolyMap j ψ (P.eval 0) = taylorPolyMap j ψ (ζ P); rw [PolyMap.evalCLM_apply]
  have hcd : ContDiffOn ℝ ∞ (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘
      fun P : V ↦ (taylorPolyMap j ψ (P.eval 0), P)) S :=
    (PolyMap.contDiff_polyComp d j).comp_contDiffOn (hcomp_cd.prodMk contDiffOn_id)
  refine hcd.congr fun P hP ↦ ?_
  exact polyPushforward_eq_polyComp_taylorPolyMap
    (((hψ (P.eval 0) hP).contDiffAt (hU.mem_nhds hP)).of_le (by simp))

/-! ### Section 7: Jet-order reduction lemmas for `polyPushforward` -/

/-- If `f : ℝ^d → ℝ^d` is smooth on an open neighborhood `U` of `Q(0)` and agrees with `0` to
order `i + j` at `Q(0)`, then the induced pushforward `f_* : PolyMap d j ℝ^d → PolyMap d j ℝ^d`
agrees with `0` to order `i` at `Q`. -/
theorem agreeToOrder_polyPushforward_zero {d j i : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ ∞ f U)
    {Q : PolyMap d j (EuclideanSpace ℝ (Fin d))} (hQ : Q.eval 0 ∈ U)
    (h : AgreeToOrderEuclid (i + j) (Q.eval 0) f 0) :
    AgreeToOrderEuclid i Q (polyPushforward j f) 0 := by
  let V := PolyMap d j (EuclideanSpace ℝ (Fin d))
  let p : EuclideanSpace ℝ (Fin d) := Q.eval 0
  let ζ : V →L[ℝ] EuclideanSpace ℝ (Fin d) := PolyMap.evalCLM (W := EuclideanSpace ℝ (Fin d)) 0
  have hfp : ContDiffAt ℝ ∞ f p := (hf p hQ).contDiffAt (hU.mem_nhds hQ)
  have hη : ∀ α : MultiIndexLe d j, AgreeToOrderEuclid i p
      (fun x ↦ PolyMap.smulVec (shiftedMonomialPoly d j α x) (multiIndexPartial α.1 f x)) 0 := by
    intro α
    have hpart_cd : ContDiffAt ℝ i (multiIndexPartial α.1 f) p :=
      ((contDiffOn_multiIndexPartial hf hU α.1 p hQ).contDiffAt (hU.mem_nhds hQ)).of_le (by simp)
    have hH_cd : ContDiffAt ℝ i (shiftedMonomialPoly d j α) p :=
      (contDiff_shiftedMonomialPoly d j α).contDiffAt.of_le (by simp)
    have hprod : AgreeToOrderEuclid i p
        (fun x ↦ (shiftedMonomialPoly d j α x, multiIndexPartial α.1 f x))
        (fun x ↦ (shiftedMonomialPoly d j α x, (0 : EuclideanSpace ℝ (Fin d)))) :=
      AgreeToOrderEuclid.prodMk hH_cd hH_cd hpart_cd contDiffAt_const
        (AgreeToOrderEuclid.refl i p _) (h.multiIndexPartial_zero (hfp.of_le (by simp)) α)
    let B : PolyMap d j ℝ × EuclideanSpace ℝ (Fin d) → V := fun q ↦ PolyMap.smulVec q.1 q.2
    have hcomp := AgreeToOrderEuclid.comp_left (hH_cd.prodMk hpart_cd)
      (hH_cd.prodMk contDiffAt_const)
      ((PolyMap.contDiff_smulVec_uncurry (d := d) (j := j)
        (W := EuclideanSpace ℝ (Fin d))).contDiffAt.of_le (by simp)) (ψ := B) hprod
    have hB0 : B ∘ (fun x ↦ (shiftedMonomialPoly d j α x, (0 : EuclideanSpace ℝ (Fin d)))) = 0 := by
      funext x; simp [B]
    rwa [hB0] at hcomp
  have hτ : AgreeToOrderEuclid i p (taylorPolyMap j f) 0 := by
    have hsum := AgreeToOrderEuclid.sum (s := Finset.univ)
      (f := fun (α : MultiIndexLe d j) x ↦
        PolyMap.smulVec (shiftedMonomialPoly d j α x) (multiIndexPartial α.1 f x))
      (g := fun (_ : MultiIndexLe d j) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : V))
      (fun α _ ↦ (PolyMap.contDiff_smulVec_uncurry.contDiffAt.of_le (by simp)).comp p
        (((contDiff_shiftedMonomialPoly d j α).contDiffAt.of_le (by simp)).prodMk
          (((contDiffOn_multiIndexPartial hf hU α.1 p hQ).contDiffAt
            (hU.mem_nhds hQ)).of_le (by simp))))
      (fun _ _ ↦ contDiffAt_const) (fun α _ ↦ hη α)
    rwa [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ ∑ _α : MultiIndexLe d j, (0 : V)) =
      (0 : EuclideanSpace ℝ (Fin d) → V) from by funext y; simp] at hsum
  have hτ_cd : ContDiffAt ℝ i (taylorPolyMap j f) p :=
    ((contDiffOn_taylorPolyMap j hf hU p hQ).contDiffAt (hU.mem_nhds hQ)).of_le (by simp)
  have hζQ : ζ Q = p := PolyMap.evalCLM_apply 0 Q
  have hζ_cd : ContDiffAt ℝ i (⇑ζ) Q := (ζ.contDiff (n := ∞)).contDiffAt.of_le (by simp)
  have h0_cd : ContDiffAt ℝ i (0 : EuclideanSpace ℝ (Fin d) → V) (ζ Q) := contDiffAt_const
  have hμ : AgreeToOrderEuclid i Q
      (fun P : V ↦ ((taylorPolyMap j f ∘ ζ) P, P)) (fun P : V ↦ ((0 : V), P)) :=
    AgreeToOrderEuclid.prodMk ((hζQ.symm ▸ hτ_cd).comp Q hζ_cd) contDiffAt_const
      contDiffAt_id contDiffAt_id
      (AgreeToOrderEuclid.comp_right hζ_cd (hζQ.symm ▸ hτ_cd) h0_cd (hζQ.symm ▸ hτ))
      (AgreeToOrderEuclid.refl i Q _root_.id)
  have hΩ : AgreeToOrderEuclid i Q
      (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘
        fun P : V ↦ ((taylorPolyMap j f ∘ ζ) P, P))
      (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘ fun P : V ↦ ((0 : V), P)) :=
    AgreeToOrderEuclid.comp_left (((hζQ.symm ▸ hτ_cd).comp Q hζ_cd).prodMk contDiffAt_id)
      (contDiffAt_const.prodMk contDiffAt_id)
      ((PolyMap.contDiff_polyComp d j).contDiffAt.of_le (by simp)) hμ
  have hleft_ev : (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘
      fun P : V ↦ ((taylorPolyMap j f ∘ ζ) P, P)) =ᶠ[𝓝 Q] polyPushforward j f := by
    have hQmem : Q ∈ ζ ⁻¹' U := by change ζ Q ∈ U; rw [hζQ]; exact hQ
    filter_upwards [(hU.preimage ζ.continuous).mem_nhds hQmem] with P hP
    have hPU : P.eval 0 ∈ U := by have h1 : ζ P ∈ U := hP; rwa [PolyMap.evalCLM_apply] at h1
    change PolyMap.polyComp (taylorPolyMap j f (ζ P)) P = polyPushforward j f P
    rw [PolyMap.evalCLM_apply]
    exact (polyPushforward_eq_polyComp_taylorPolyMap
      (((hf (P.eval 0) hPU).contDiffAt (hU.mem_nhds hPU)).of_le (by simp))).symm
  rw [show (Function.uncurry (PolyMap.polyComp (d := d) (j := j)) ∘
      fun P : V ↦ ((0 : V), P)) = 0 from by funext P; simp] at hΩ
  exact hΩ.congr_of_eventuallyEq hleft_ev Filter.EventuallyEq.rfl

private theorem exists_add_of_sum_le_add {d i j : ℕ} {σ : Fin d → ℕ} (hσ : ∑ k, σ k ≤ i + j) :
    ∃ (α β : Fin d → ℕ), ∑ k, α k ≤ i ∧ ∑ k, β k ≤ j ∧ σ = α + β := by
  induction d generalizing i j with
  | zero => exact ⟨0, 0, by simp, by simp, funext fun k ↦ Fin.elim0 k⟩
  | succ d ih =>
    let a0 : ℕ := min (σ 0) i; let b0 : ℕ := σ 0 - a0
    have hsplit : ∑ k : Fin (d + 1), σ k = σ 0 + ∑ k : Fin d, σ k.succ := Fin.sum_univ_succ σ
    obtain ⟨α', β', hα', hβ', htail⟩ := ih (σ := fun k : Fin d ↦ σ k.succ) (i := i - a0)
      (j := j - b0) (by omega)
    refine ⟨Fin.cons a0 α', Fin.cons b0 β', ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
    · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega
    · ext k; refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp only [Fin.cons_zero, Pi.add_apply]; omega
      · simpa using congrFun htail k'

/-- Equivalence of `(i + j)`-order vanishing of `f` at `0` and `i`-order vanishing of the induced
polynomial pushforward `f_*` at `id_E ∈ PolyMap d j ℝ^d` (assuming `1 ≤ j`). -/
theorem agreeToOrder_polyPushforward_zero_iff {d j i : ℕ} (hj : 1 ≤ j)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ ∞ f U)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ U) :
    AgreeToOrderEuclid (i + j) 0 f 0 ↔
      AgreeToOrderEuclid i (PolyMap.id d j hj) (polyPushforward j f) 0 := by
  have hI0 : (PolyMap.id d j hj).eval 0 = 0 := PolyMap.id_eval_apply d j hj 0
  have hIU : (PolyMap.id d j hj).eval 0 ∈ U := by rwa [hI0]
  refine ⟨fun h ↦ agreeToOrder_polyPushforward_zero hU hf hIU (by rwa [hI0]), fun h ↦ ?_⟩
  let I := PolyMap.id d j hj
  have hf0 : ContDiffAt ℝ ∞ f 0 := (hf 0 h0).contDiffAt (hU.mem_nhds h0)
  let F : PolyMap d (i + j) (EuclideanSpace ℝ (Fin d)) := taylorPolyMap (i + j) f 0
  have hFf : AgreeToOrderEuclid (i + j) 0 F.eval f :=
    taylorPolyMap_agreeToOrder (i + j) (hf0.of_le (by simp))
  suffices hF0 : F = 0 by
    exact hFf.symm.trans (by rw [show F.eval = 0 from by rw [hF0]; funext x; simp]
                             exact AgreeToOrderEuclid.refl _ _ _)
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := F.eval - f
  have hφ_cd : ContDiffOn ℝ ∞ φ U := F.contDiff.contDiffOn.sub hf
  have hφ0 : AgreeToOrderEuclid (i + j) 0 φ 0 :=
    (AgreeToOrderEuclid.sub_zero_iff (F.contDiff.contDiffAt.of_le (by simp))
      (hf0.of_le (by simp))).mpr hFf
  have hφ_push : AgreeToOrderEuclid i I (polyPushforward j φ) 0 :=
    agreeToOrder_polyPushforward_zero hU hφ_cd hIU (by rwa [hI0])
  let ζ : PolyMap d j (EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    PolyMap.evalCLM (W := EuclideanSpace ℝ (Fin d)) 0
  have hopen : IsOpen { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) | P.eval 0 ∈ U } := by
    convert hU.preimage ζ.continuous using 1; ext P; simp [ζ]
  have hI_mem : I ∈ { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) | P.eval 0 ∈ U } := hIU
  have hF_push_ev : polyPushforward j F.eval =ᶠ[𝓝 I]
      polyPushforward j φ + polyPushforward j f := by
    filter_upwards [hopen.mem_nhds hI_mem] with P hP
    have hfP : ContDiffAt ℝ j f (P.eval 0) :=
      ((hf (P.eval 0) hP).contDiffAt (hU.mem_nhds hP)).of_le (by simp)
    have hφP : ContDiffAt ℝ j φ (P.eval 0) := (F.contDiff.contDiffAt.of_le (by simp)).sub hfP
    rw [Pi.add_apply, show F.eval = φ + f from by ext x; simp [φ], polyPushforward_add j hφP hfP]
  have hF_push : AgreeToOrderEuclid i I (polyPushforward j F.eval) 0 := by
    have hsum : AgreeToOrderEuclid i I (polyPushforward j φ + polyPushforward j f) (0 + 0) :=
      hφ_push.add
        (((contDiffOn_polyPushforward j hφ_cd hU I hI_mem).contDiffAt
          (hopen.mem_nhds hI_mem)).of_le (by simp))
        (((contDiffOn_polyPushforward j hf hU I hI_mem).contDiffAt
          (hopen.mem_nhds hI_mem)).of_le (by simp))
        contDiffAt_const contDiffAt_const h
    rw [add_zero] at hsum
    exact hsum.congr_of_eventuallyEq hF_push_ev.symm Filter.EventuallyEq.rfl
  let Λ : EuclideanSpace ℝ (Fin d) → PolyMap d j (EuclideanSpace ℝ (Fin d)) :=
    fun w ↦ polyPushforward j F.eval (PolyMap.translate d j hj w)
  have hF_push_cd : ContDiff ℝ ∞ (polyPushforward j F.eval) := by
    have hon := contDiffOn_polyPushforward j F.contDiff.contDiffOn isOpen_univ
    have huniv : { P : PolyMap d j (EuclideanSpace ℝ (Fin d)) |
        P.eval 0 ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) } = Set.univ := by ext P; simp
    rw [huniv] at hon; exact contDiffOn_univ.mp hon
  have hΛ0 : AgreeToOrderEuclid i 0 Λ 0 :=
    AgreeToOrderEuclid.comp_right
      ((PolyMap.contDiff_translate d j hj).contDiffAt.of_le (by simp))
      (hF_push_cd.contDiffAt.of_le (by simp)) contDiffAt_const
      (by rwa [PolyMap.translate_zero d j hj])
  have hΛ_cd : ContDiff ℝ ∞ Λ := hF_push_cd.comp (PolyMap.contDiff_translate d j hj)
  apply PolyMap.ext; funext σ
  obtain ⟨α_fun, β_fun, hα, hβ, hσ⟩ := exists_add_of_sum_le_add σ.2
  let α : MultiIndexLe d i := ⟨α_fun, hα⟩; let β : MultiIndexLe d j := ⟨β_fun, hβ⟩
  have h0_cd : ContDiffAt ℝ i
      (0 : EuclideanSpace ℝ (Fin d) → PolyMap d j (EuclideanSpace ℝ (Fin d))) 0 := contDiffAt_const
  have hcoeff_zero := congrArg (fun P : PolyMap d j (EuclideanSpace ℝ (Fin d)) ↦ P.coeff β)
    (by simpa [multiIndexPartial_zero_fun] using
      (agreeToOrderEuclid_iff_multiIndexPartial (hΛ_cd.contDiffAt.of_le (by simp)) h0_cd).mp hΛ0 α :
      multiIndexPartial α.1 Λ 0 = 0)
  have hcomm : (multiIndexPartial α.1 Λ 0).coeff β =
      multiIndexPartial α.1 (fun w ↦ (Λ w).coeff β) 0 :=
    ((PolyMap.coeffCLM (d := d) (j := j) (W := EuclideanSpace ℝ (Fin d))
      β).coordinateDeriv_comp_left (multiIndexWord α.1) (hΛ_cd.of_le (by simp)) 0).symm
  have hcoeff : (fun w ↦ (Λ w).coeff β) =
      (multiFactorial β.1 : ℝ)⁻¹ • multiIndexPartial β.1 F.eval := funext fun w ↦ by
    change (polyPushforward j F.eval (PolyMap.translate d j hj w)).coeff β = _
    rw [polyPushforward_def, show F.eval ∘ (PolyMap.translate d j hj w).eval =
      fun x ↦ F.eval (x + w) from funext fun x ↦ by simp [add_comm], taylorPolyMap_zero_coeff,
      multiIndexPartial_comp_add β.1 F.contDiff w 0, zero_add]; rfl
  rw [PolyMap.coeff_zero, hcomm, hcoeff, multiIndexPartial_const_smul, Pi.smul_apply,
    multiIndexPartial_multiIndexPartial α.1 β.1 (F.contDiff.contDiffAt.of_le (by simp)),
    ← hσ, F.multiIndexPartial_eval_zero σ.1] at hcoeff_zero
  simp only [σ.2, ↓reduceDIte, smul_smul] at hcoeff_zero
  have hpos : (multiFactorial β.1 : ℝ)⁻¹ * (multiFactorial σ.1 : ℝ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β.1)))
      (Nat.cast_ne_zero.mpr (multiFactorial_ne_zero σ.1))
  exact (smul_eq_zero.mp hcoeff_zero).resolve_left hpos


end PolyPushforward

end Papers.arxiv_1608_06595
