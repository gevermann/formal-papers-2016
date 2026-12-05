module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Hoai Hoang, "Degeneration of Fermat
   hypersurfaces in positive characteristic", arXiv:1604.01936v1,
   https://arxiv.org/abs/1604.01936. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1604_01936.ProjectionGeometry

/-!
# Projection from the Singular Point and Fiber Dichotomy (`arXiv:1604.01936`)

This module formalizes the linear projection `φ : ℙ^n \ {P_0} → ℙ^{n-1}` from `P_0`, the
invariant loci `H_s = {F_q = 0}` and `V_s = {F_q = 0, F_{q+1} = 0}`, and the three-way fiber
dichotomy (`Thesis.tex:586-597`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1604_01936.projFromBasePoint`: projection from `P_0 = [0 : … : 0 : 1]`.
- `Papers.arxiv_1604_01936.normalFormProjHyperplaneSet`,
  `Papers.arxiv_1604_01936.normalFormProjHypersurfaceSet`: invariant loci `H_s` and `V_s`.
- `Papers.arxiv_1604_01936.projFromBasePointFiber`,
  `Papers.arxiv_1604_01936.projFromBasePointFiberEquiv`,
  `Papers.arxiv_1604_01936.projFromBasePointFiber_eq_empty_of_mem_diff`,
  `Papers.arxiv_1604_01936.projFromBasePointFiber_eq_singleton_of_notMem`,
  `Papers.arxiv_1604_01936.projFromBasePointFiber_eq_line_of_mem`:
  fiber equivalence and empty / singleton / punctured-line trichotomy.
-/

public section

namespace Papers.arxiv_1604_01936

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Matrix LinearAlgebra.Projectivization

section ProjectionInvariants

/-- Prepending `μ` at the end of a nonzero vector `y` yields a nonzero vector. -/
theorem snoc_ne_zero_of_ne_zero {k : Type*} [Field k] {n : ℕ} {y : Fin n → k}
    (hy : y ≠ 0) (μ : k) : Fin.snoc (α := fun _ ↦ k) y μ ≠ 0 := by
  intro h0
  apply hy
  ext j
  have hj := congrFun h0 j.castSucc
  simpa [Fin.snoc_castSucc (α := fun _ ↦ k)] using hj

private lemma mk_snoc_ne_basePoint {k : Type*} [Field k] {n : ℕ} {y : Fin n → k}
    (hy : y ≠ 0) (μ : k) :
    Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ) (snoc_ne_zero_of_ne_zero hy μ) ≠
      basePoint k n := by
  intro h
  rw [mk_eq_basePoint_iff (snoc_ne_zero_of_ne_zero hy μ)] at h
  apply hy
  ext j
  have hj := h j.castSucc j.isLt
  simpa [Fin.snoc_castSucc (α := fun _ ↦ k)] using hj

private lemma projFromBasePoint_rep_ne_zero {k : Type*} [Field k] {n : ℕ}
    {x : ℙ k (Fin (n + 1) → k)} (hx : x ≠ basePoint k n) :
    x.rep ∘ Fin.castSucc ≠ 0 := by
  intro h0
  apply hx
  rw [← x.mk_rep, mk_eq_basePoint_iff x.rep_ne_zero]
  intro j hj
  have hj' : j = (⟨(j : ℕ), hj⟩ : Fin n).castSucc := Fin.ext rfl
  rw [hj']
  exact congrFun h0 ⟨(j : ℕ), hj⟩

/-- Linear projection `φ : ℙ^n \ {P_0} → ℙ^{n-1}` from `P_0` (`Thesis.tex:586`). -/
noncomputable def projFromBasePoint (k : Type*) [Field k] {n : ℕ}
    (x : ℙ k (Fin (n + 1) → k)) (hx : x ≠ basePoint k n) : ℙ k (Fin n → k) :=
  Projectivization.mk k (x.rep ∘ Fin.castSucc) (projFromBasePoint_rep_ne_zero hx)

/-- Action of `projFromBasePoint` on homogeneous coordinates. -/
@[simp]
theorem projFromBasePoint_mk {k : Type*} [Field k] {n : ℕ} {v : Fin (n + 1) → k} (hv : v ≠ 0)
    (hx : Projectivization.mk k v hv ≠ basePoint k n) (hvc : v ∘ Fin.castSucc ≠ 0) :
    projFromBasePoint k (Projectivization.mk k v hv) hx =
      Projectivization.mk k (v ∘ Fin.castSucc) hvc := by
  rw [projFromBasePoint, Projectivization.mk_eq_mk_iff']
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  refine ⟨c, funext fun j ↦ ?_⟩
  simpa [Function.comp_apply, Units.smul_def] using congrFun hc j.castSucc

/-- Projection of `[Fin.snoc y μ]` equals `[y]`. -/
theorem projFromBasePoint_snoc {k : Type*} [Field k] {n : ℕ} {y : Fin n → k} (hy : y ≠ 0)
    (μ : k) (hsn : Fin.snoc (α := fun _ ↦ k) y μ ≠ 0)
    (hx : Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ) hsn ≠ basePoint k n) :
    projFromBasePoint k (Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ) hsn) hx =
      Projectivization.mk k y hy := by
  have hcomp : Fin.snoc (α := fun _ ↦ k) y μ ∘ Fin.castSucc = y :=
    funext fun j ↦ by simp [Fin.snoc_castSucc (α := fun _ ↦ k)]
  have hvc : Fin.snoc (α := fun _ ↦ k) y μ ∘ Fin.castSucc ≠ 0 := by rwa [hcomp]
  rw [projFromBasePoint_mk hsn hx hvc]
  simp only [hcomp]

/-- The hyperplane locus `H_s = {F_q = 0} ⊆ ℙ^{n-1}` (`Thesis.tex:597`). -/
noncomputable def normalFormProjHyperplaneSet (k : Type*) [Field k] (q n s : ℕ) :
    Set (ℙ k (Fin n → k)) :=
  (normalFormTailRestricted k q n s).hypersurfaceLocus

/-- Definitional unfolding of `normalFormProjHyperplaneSet`. -/
theorem normalFormProjHyperplaneSet_def (k : Type*) [Field k] (q n s : ℕ) :
    normalFormProjHyperplaneSet k q n s =
      (normalFormTailRestricted k q n s).hypersurfaceLocus := by
  rfl

/-- `H_n = Set.univ` in `ℙ^{n-1}`. -/
@[simp]
theorem normalFormProjHyperplaneSet_self (k : Type*) [Field k] (q n : ℕ) :
    normalFormProjHyperplaneSet k q n n = Set.univ := by
  ext Q
  simp [normalFormProjHyperplaneSet_def]

/-- Homogeneous-coordinate membership in `H_s`. -/
@[simp]
theorem mk_mem_normalFormProjHyperplaneSet_iff {k : Type*} [Field k] (q n s : ℕ)
    {y : Fin n → k} (hy : y ≠ 0) :
    Projectivization.mk k y hy ∈ normalFormProjHyperplaneSet k q n s ↔
      eval y (normalFormTailRestricted k q n s) = 0 := by
  rw [normalFormProjHyperplaneSet_def]
  exact mk_mem_hypersurfaceLocus_iff (isHomogeneous_normalFormTailRestricted k q n s) y hy

/-- The projection hypersurface locus `V_s = {F_q = 0, F_{q+1} = 0} ⊆ ℙ^{n-1}`
(`Thesis.tex:597`). -/
noncomputable def normalFormProjHypersurfaceSet (k : Type*) [Field k] (q n s : ℕ) :
    Set (ℙ k (Fin n → k)) :=
  (normalFormTailRestricted k q n s).hypersurfaceLocus ∩
    (normalFormBaseRestricted k q n s).hypersurfaceLocus

/-- Definitional unfolding of `normalFormProjHypersurfaceSet`. -/
theorem normalFormProjHypersurfaceSet_def (k : Type*) [Field k] (q n s : ℕ) :
    normalFormProjHypersurfaceSet k q n s =
      (normalFormTailRestricted k q n s).hypersurfaceLocus ∩
        (normalFormBaseRestricted k q n s).hypersurfaceLocus := by
  rfl

/-- Homogeneous-coordinate membership in `V_s`. -/
@[simp]
theorem mk_mem_normalFormProjHypersurfaceSet_iff {k : Type*} [Field k] (q n s : ℕ)
    {y : Fin n → k} (hy : y ≠ 0) :
    Projectivization.mk k y hy ∈ normalFormProjHypersurfaceSet k q n s ↔
      eval y (normalFormTailRestricted k q n s) = 0 ∧
        eval y (normalFormBaseRestricted k q n s) = 0 := by
  rw [normalFormProjHypersurfaceSet_def, Set.mem_inter_iff,
    mk_mem_hypersurfaceLocus_iff (isHomogeneous_normalFormTailRestricted k q n s) y hy,
    mk_mem_hypersurfaceLocus_iff (isHomogeneous_normalFormBaseRestricted k q n s) y hy]

/-- `V_s` equals `Projectivization.zeroLocus ![F_q, F_{q+1}]`. -/
theorem normalFormProjHypersurfaceSet_eq_zeroLocus (k : Type*) [Field k] (q n s : ℕ) :
    normalFormProjHypersurfaceSet k q n s =
      Projectivization.zeroLocus
        ![normalFormTailRestricted k q n s, normalFormBaseRestricted k q n s] := by
  ext Q
  simp only [normalFormProjHypersurfaceSet_def, Set.mem_inter_iff, mem_hypersurfaceLocus_iff,
    Projectivization.mem_zeroLocus_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Fiber `φ⁻¹(Q) ∩ (X_s \ {P_0})` (`Thesis.tex:592-596`). -/
def projFromBasePointFiber (k : Type*) [Field k] (q n s : ℕ) (Q : ℙ k (Fin n → k)) :
    Set (ℙ k (Fin (n + 1) → k)) :=
  {P | ∃ hP : P ≠ basePoint k n,
    projFromBasePoint k P hP = Q ∧ P ∈ hermitianLocus q (normalFormMatrix k n s)}

/-- Definitional unfolding of `projFromBasePointFiber`. -/
theorem projFromBasePointFiber_def (k : Type*) [Field k] (q n s : ℕ) (Q : ℙ k (Fin n → k)) :
    projFromBasePointFiber k q n s Q =
      {P | ∃ hP : P ≠ basePoint k n,
        projFromBasePoint k P hP = Q ∧ P ∈ hermitianLocus q (normalFormMatrix k n s)} := by
  rfl

private lemma eval_snoc_hermitianPoly_normalFormMatrix {k : Type*} [Field k] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) (y : Fin n → k) (μ : k) :
    eval (Fin.snoc (α := fun _ ↦ k) y μ) (hermitianPoly q (normalFormMatrix k n s)) =
      eval y (normalFormTailRestricted k q n s) * μ +
        eval y (normalFormBaseRestricted k q n s) := by
  rw [hermitianPoly_normalFormMatrix_eq k q hs, map_add, map_mul, eval_X,
    Fin.snoc_last (α := fun _ ↦ k), eval_normalFormTailPoly, eval_normalFormBasePoly]
  have hcomp : Fin.snoc (α := fun _ ↦ k) y μ ∘ Fin.castSucc = y :=
    funext fun j ↦ by simp [Fin.snoc_castSucc (α := fun _ ↦ k)]
  rw [hcomp, eval_normalFormTailRestricted]
  congr 2
  split_ifs with hlt
  · have hcast : (⟨n - 1, by omega⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
  · rfl

/-- Canonical bijection between the fiber `φ⁻¹([y]) ∩ (X_s \ {P_0})` and
`{μ : k | F_q(y) * μ + F_{q+1}(y) = 0}` (`Thesis.tex:590`). -/
noncomputable def projFromBasePointFiberEquiv {k : Type*} [Field k] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) {y : Fin n → k} (hy : y ≠ 0) :
    projFromBasePointFiber k q n s (Projectivization.mk k y hy) ≃
      {μ : k | eval y (normalFormTailRestricted k q n s) * μ +
        eval y (normalFormBaseRestricted k q n s) = 0} where
  toFun P :=
    let hP := P.2.choose
    let hproj := P.2.choose_spec.1
    let hex := (Projectivization.mk_eq_mk_iff k (P.1.rep ∘ Fin.castSucc) y
      (projFromBasePoint_rep_ne_zero hP) hy).mp (by
        have h1 : Projectivization.mk k (P.1.rep ∘ Fin.castSucc)
            (projFromBasePoint_rep_ne_zero hP) = projFromBasePoint k P.1 hP := rfl
        rw [h1, hproj])
    let c : kˣ := hex.choose
    ⟨c⁻¹.1 * P.1.rep (Fin.last n), by
      have hc : c • y = P.1.rep ∘ Fin.castSucc := hex.choose_spec
      have hsn : c⁻¹.1 • P.1.rep =
          Fin.snoc (α := fun _ ↦ k) y (c⁻¹.1 * P.1.rep (Fin.last n)) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.snoc_last (α := fun _ ↦ k)]
        · have hj := congrFun hc j
          have hc' : c⁻¹.1 * (P.1.rep ∘ Fin.castSucc) j = y j := by
            rw [← hj]
            change c⁻¹.1 * (c.1 * y j) = y j
            rw [← mul_assoc, Units.inv_mul, one_mul]
          simpa [Fin.snoc_castSucc (α := fun _ ↦ k)] using hc'
      have hmem : P.1 ∈ hermitianLocus q (normalFormMatrix k n s) := P.2.choose_spec.2
      rw [hermitianLocus_def] at hmem
      have hev0 : eval P.1.rep (hermitianPoly q (normalFormMatrix k n s)) = 0 :=
        (mem_hypersurfaceLocus_iff_eval_rep (isHomogeneous_hermitianPoly q _) P.1).mp hmem
      have hev : eval (c⁻¹.1 • P.1.rep) (hermitianPoly q (normalFormMatrix k n s)) = 0 := by
        rw [(isHomogeneous_hermitianPoly q _).eval_smul, hev0, mul_zero]
      rwa [hsn, eval_snoc_hermitianPoly_normalFormMatrix q hs] at hev⟩
  invFun μ :=
    ⟨Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ.1) (snoc_ne_zero_of_ne_zero hy μ.1),
      ⟨mk_snoc_ne_basePoint hy μ.1,
        projFromBasePoint_snoc hy μ.1 (snoc_ne_zero_of_ne_zero hy μ.1)
          (mk_snoc_ne_basePoint hy μ.1),
        by
          rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff
            (isHomogeneous_hermitianPoly q _), eval_snoc_hermitianPoly_normalFormMatrix q hs]
          exact μ.2⟩⟩
  left_inv P := by
    ext1
    dsimp only
    set hP := P.2.choose
    set hproj := P.2.choose_spec.1
    set hex := (Projectivization.mk_eq_mk_iff k (P.1.rep ∘ Fin.castSucc) y
      (projFromBasePoint_rep_ne_zero hP) hy).mp (by
        have h1 : Projectivization.mk k (P.1.rep ∘ Fin.castSucc)
            (projFromBasePoint_rep_ne_zero hP) = projFromBasePoint k P.1 hP := rfl
        rw [h1, hproj])
    set c := hex.choose
    have hc : c • y = P.1.rep ∘ Fin.castSucc := hex.choose_spec
    have hsn : c⁻¹.1 • P.1.rep =
        Fin.snoc (α := fun _ ↦ k) y (c⁻¹.1 * P.1.rep (Fin.last n)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc_last (α := fun _ ↦ k)]
      · have hj := congrFun hc j
        have hc' : c⁻¹.1 * (P.1.rep ∘ Fin.castSucc) j = y j := by
          rw [← hj]
          change c⁻¹.1 * (c.1 * y j) = y j
          rw [← mul_assoc, Units.inv_mul, one_mul]
        simpa [Fin.snoc_castSucc (α := fun _ ↦ k)] using hc'
    conv_rhs => rw [← P.1.mk_rep]
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨c⁻¹, hsn⟩
  right_inv μ := by
    ext1
    dsimp only
    set Pval := Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ.1)
      (snoc_ne_zero_of_ne_zero hy μ.1)
    set hexP : ∃ hP : Pval ≠ basePoint k n,
        projFromBasePoint k Pval hP = Projectivization.mk k y hy ∧
        Pval ∈ hermitianLocus q (normalFormMatrix k n s) :=
      ⟨mk_snoc_ne_basePoint hy μ.1,
        projFromBasePoint_snoc hy μ.1 (snoc_ne_zero_of_ne_zero hy μ.1)
          (mk_snoc_ne_basePoint hy μ.1),
        by
          rw [hermitianLocus_def, mk_mem_hypersurfaceLocus_iff
            (isHomogeneous_hermitianPoly q _), eval_snoc_hermitianPoly_normalFormMatrix q hs]
          exact μ.2⟩
    set hP := hexP.choose
    set hproj := hexP.choose_spec.1
    set hex := (Projectivization.mk_eq_mk_iff k (Pval.rep ∘ Fin.castSucc) y
      (projFromBasePoint_rep_ne_zero hP) hy).mp (by
        have h1 : Projectivization.mk k (Pval.rep ∘ Fin.castSucc)
            (projFromBasePoint_rep_ne_zero hP) = projFromBasePoint k Pval hP := rfl
        rw [h1, hproj])
    set c := hex.choose
    have hc : c • y = Pval.rep ∘ Fin.castSucc := hex.choose_spec
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff k Pval.rep
      (Fin.snoc (α := fun _ ↦ k) y μ.1) Pval.rep_ne_zero
      (snoc_ne_zero_of_ne_zero hy μ.1)).mp Pval.mk_rep
    have hcu : c = u := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
      have h1 := congrFun hc j₀
      have h2 := congrFun hu j₀.castSucc
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
        Fin.snoc_castSucc (α := fun _ ↦ k)] at h1 h2
      have heq : c.1 * y j₀ = u.1 * y j₀ := h1.trans h2.symm
      exact Units.ext (mul_right_cancel₀ hj₀ heq)
    have hlast := congrFun hu (Fin.last n)
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_last (α := fun _ ↦ k)] at hlast
    rw [hcu, ← hlast, ← mul_assoc, Units.inv_mul, one_mul]

/-- Fiber dichotomy case 1: for `Q ∈ H_s \ V_s`, the fiber is empty (`Thesis.tex:593`). -/
theorem projFromBasePointFiber_eq_empty_of_mem_diff {k : Type*} [Field k] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) {Q : ℙ k (Fin n → k)}
    (hQ1 : Q ∈ normalFormProjHyperplaneSet k q n s)
    (hQ2 : Q ∉ normalFormProjHypersurfaceSet k q n s) :
    projFromBasePointFiber k q n s Q = ∅ := by
  induction Q using Projectivization.ind with | h y hy =>
  rw [mk_mem_normalFormProjHyperplaneSet_iff] at hQ1
  rw [mk_mem_normalFormProjHypersurfaceSet_iff] at hQ2
  have hbase : eval y (normalFormBaseRestricted k q n s) ≠ 0 := fun h0 ↦ hQ2 ⟨hQ1, h0⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro P hP
  have hmem := (projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩).2
  generalize ((projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩) : k) = μ at hmem
  change eval y (normalFormTailRestricted k q n s) * μ +
    eval y (normalFormBaseRestricted k q n s) = 0 at hmem
  rw [hQ1, zero_mul, zero_add] at hmem
  exact hbase hmem

/-- Fiber dichotomy case 2: for `Q = [y] ∉ H_s`, the fiber is a singleton (`Thesis.tex:594`). -/
theorem projFromBasePointFiber_eq_singleton_of_notMem {k : Type*} [Field k] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) {y : Fin n → k} (hy : y ≠ 0)
    (hQ : Projectivization.mk k y hy ∉ normalFormProjHyperplaneSet k q n s) :
    projFromBasePointFiber k q n s (Projectivization.mk k y hy) =
      {Projectivization.mk k
        (Fin.snoc (α := fun _ ↦ k) y
          (-(eval y (normalFormBaseRestricted k q n s)) /
            eval y (normalFormTailRestricted k q n s)))
        (by
          intro h0; apply hy; ext j
          simpa [Fin.snoc_castSucc (α := fun _ ↦ k)] using congrFun h0 j.castSucc)} := by
  rw [mk_mem_normalFormProjHyperplaneSet_iff] at hQ
  set μ₀ : k := -(eval y (normalFormBaseRestricted k q n s)) /
    eval y (normalFormTailRestricted k q n s)
  ext P
  constructor
  · intro hP
    have heq := (projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩).2
    change eval y (normalFormTailRestricted k q n s) *
      (projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩).1 +
      eval y (normalFormBaseRestricted k q n s) = 0 at heq
    have hμ : (projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩).1 = μ₀ := by
      apply eq_div_of_mul_eq hQ
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left heq
    have hpair : (⟨P, hP⟩ : projFromBasePointFiber k q n s (Projectivization.mk k y hy)) =
        (projFromBasePointFiberEquiv q hs hy).symm ⟨μ₀, by
          change eval y (normalFormTailRestricted k q n s) * μ₀ +
            eval y (normalFormBaseRestricted k q n s) = 0
          dsimp only [μ₀]
          rw [mul_div_cancel₀ _ hQ, neg_add_cancel]⟩ := by
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext hμ
    exact congrArg Subtype.val hpair
  · rintro rfl
    exact ((projFromBasePointFiberEquiv q hs hy).symm ⟨μ₀, by
      change eval y (normalFormTailRestricted k q n s) * μ₀ +
        eval y (normalFormBaseRestricted k q n s) = 0
      dsimp only [μ₀]
      rw [mul_div_cancel₀ _ hQ, neg_add_cancel]⟩).2

/-- Fiber dichotomy case 3: for `Q = [y] ∈ V_s`, the fiber is the entire punctured line
`φ⁻¹(Q) \ {P_0}` (`Thesis.tex:595`). -/
theorem projFromBasePointFiber_eq_line_of_mem {k : Type*} [Field k] (q : ℕ) {n s : ℕ}
    (hs : s ≤ n) {y : Fin n → k} (hy : y ≠ 0)
    (hQ : Projectivization.mk k y hy ∈ normalFormProjHypersurfaceSet k q n s) :
    projFromBasePointFiber k q n s (Projectivization.mk k y hy) =
      Set.range (fun μ : k ↦
        Projectivization.mk k (Fin.snoc (α := fun _ ↦ k) y μ) (snoc_ne_zero_of_ne_zero hy μ)) := by
  rw [mk_mem_normalFormProjHypersurfaceSet_iff] at hQ
  ext P
  constructor
  · intro hP
    let μ := (projFromBasePointFiberEquiv q hs hy ⟨P, hP⟩).1
    refine ⟨μ, ?_⟩
    have hpair := congrArg Subtype.val ((projFromBasePointFiberEquiv q hs hy).symm_apply_apply
      ⟨P, hP⟩)
    exact hpair
  · rintro ⟨μ, rfl⟩
    exact ((projFromBasePointFiberEquiv q hs hy).symm ⟨μ, by
      change eval y (normalFormTailRestricted k q n s) * μ +
        eval y (normalFormBaseRestricted k q n s) = 0
      simp [hQ.1, hQ.2]⟩).2


end ProjectionInvariants

end Papers.arxiv_1604_01936
