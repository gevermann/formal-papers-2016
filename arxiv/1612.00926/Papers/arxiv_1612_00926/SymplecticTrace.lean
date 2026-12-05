module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Ikuta, Akihiro Munemasa, "Complex
   Hadamard matrices attached to even orthogonal schemes of class 4", arXiv:1612.00926v1
   (2016-12-03), https://arxiv.org/abs/1612.00926. Original paper copyright (c) 2016 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.FieldTheory.Finite.Trace

/-!
# Symplectic-Trace Association Scheme of Class 4

Constructs the 4-class symmetric association scheme on $V \setminus \{0\}$, where
$V = F^{2m}$ ($m \ge 2$) over a finite field $F$ of characteristic $2$ and order $q \ge 4$,
using the standard alternating bilinear form and absolute trace $\mathrm{tr}_2 : F \to
\mathbb{Z}/2\mathbb{Z}$ (`tr₂_def`), proving its valencies, intersection numbers, and first
eigenmatrix. All proofs use only the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_1612_00926

open AssociationScheme
open scoped Matrix

/-! ### Section 1: Symplectic Vector Space, Form, and Binary Trace -/

section SymplecticSpace

/-- Ambient $2m$-dimensional vector space $F^{2m}$ modeled as `Fin m → F × F`. -/
abbrev SympVec (F : Type*) (m : ℕ) : Type _ := Fin m → F × F

/-- Vertex set $V \setminus \{0\}$ of the 4-class symplectic-trace scheme. -/
abbrev SympVertex (F : Type*) (m : ℕ) [Zero F] : Type _ := {x : SympVec F m // x ≠ 0}

private lemma card_sympVec (F : Type*) [Fintype F] (m : ℕ) :
    Fintype.card (SympVec F m) = Fintype.card F ^ (2 * m) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← sq, ← pow_mul, mul_comm 2 m]

/-- The vertex count $|V \setminus \{0\}| = q^{2m} - 1$. -/
theorem card_sympVertex (F : Type*) [Fintype F] [DecidableEq F] [Zero F] (m : ℕ) :
    Fintype.card (SympVertex F m) = Fintype.card F ^ (2 * m) - 1 := by
  rw [Fintype.card_subtype_compl (fun x : SympVec F m ↦ x = 0), Fintype.card_subtype_eq 0,
    card_sympVec]

/-- Standard alternating bilinear form $\langle x, y \rangle$ on `SympVec F m`. -/
def sympForm {F : Type*} {m : ℕ} [CommSemiring F] (x y : SympVec F m) : F :=
  ∑ i : Fin m, ((x i).1 * (y i).2 + (x i).2 * (y i).1)

/-- Definitional unfolding of `sympForm`. -/
theorem sympForm_def {F : Type*} {m : ℕ} [CommSemiring F] : (sympForm (F := F) (m := m)) =
    fun x y ↦ ∑ i : Fin m, ((x i).1 * (y i).2 + (x i).2 * (y i).1) := by rfl

/-- Entrywise evaluation of `sympForm`. -/
@[simp, grind =] theorem sympForm_apply {F : Type*} {m : ℕ} [CommSemiring F]
    (x y : SympVec F m) :
    sympForm x y = ∑ i : Fin m, ((x i).1 * (y i).2 + (x i).2 * (y i).1) := by rfl

/-- Symmetry of `sympForm` over a commutative semiring. -/
theorem sympForm_symm {F : Type*} {m : ℕ} [CommSemiring F] (x y : SympVec F m) :
    sympForm x y = sympForm y x := Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Alternating property $\langle x, x \rangle = 0$ in characteristic $2$. -/
theorem sympForm_self {F : Type*} {m : ℕ} [CommRing F] [CharP F 2] (x : SympVec F m) :
    sympForm x x = 0 := Finset.sum_eq_zero fun i _ ↦ by
  have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination (x i).1 * (x i).2 * h2

/-- Left additivity of `sympForm`. -/
theorem sympForm_add_left {F : Type*} {m : ℕ} [CommSemiring F] (x₁ x₂ y : SympVec F m) :
    sympForm (x₁ + x₂) y = sympForm x₁ y + sympForm x₂ y := by
  simp only [sympForm_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `sympForm`. -/
theorem sympForm_add_right {F : Type*} {m : ℕ} [CommSemiring F] (x y₁ y₂ : SympVec F m) :
    sympForm x (y₁ + y₂) = sympForm x y₁ + sympForm x y₂ := by
  rw [sympForm_symm, sympForm_add_left, sympForm_symm y₁ x, sympForm_symm y₂ x]

/-- Left scalar linearity of `sympForm`. -/
theorem sympForm_smul_left {F : Type*} {m : ℕ} [CommSemiring F] (c : F) (x y : SympVec F m) :
    sympForm (c • x) y = c * sympForm x y := by
  simp only [sympForm_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar linearity of `sympForm`. -/
theorem sympForm_smul_right {F : Type*} {m : ℕ} [CommSemiring F] (c : F) (x y : SympVec F m) :
    sympForm x (c • y) = c * sympForm x y := by
  rw [sympForm_symm, sympForm_smul_left, sympForm_symm]

/-- Right evaluation at zero. -/
theorem sympForm_zero_right {F : Type*} {m : ℕ} [CommSemiring F] (x : SympVec F m) :
    sympForm x 0 = 0 := by simp [sympForm_apply]

/-- Left evaluation at zero. -/
theorem sympForm_zero_left {F : Type*} {m : ℕ} [CommSemiring F] (y : SympVec F m) :
    sympForm 0 y = 0 := by simp [sympForm_apply]

private lemma sympForm_eval_single {F : Type*} {m : ℕ} [CommRing F] (x : SympVec F m)
    (i : Fin m) (v : F × F) :
    sympForm x (fun j ↦ if j = i then v else (0, 0)) = (x i).1 * v.2 + (x i).2 * v.1 := by
  classical
  rw [sympForm_apply, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

/-- Nondegeneracy of `sympForm` on `SympVec F m`. -/
theorem sympForm_eq_zero_forall {F : Type*} {m : ℕ} [CommRing F] {x : SympVec F m}
    (hx : ∀ y : SympVec F m, sympForm x y = 0) : x = 0 := by
  classical
  ext i
  · have h := hx fun j ↦ if j = i then (0, 1) else (0, 0)
    rw [sympForm_eval_single] at h; simpa using h
  · have h := hx fun j ↦ if j = i then (1, 0) else (0, 0)
    rw [sympForm_eval_single] at h; simpa using h

private def sympFormLin {F : Type*} {m : ℕ} [CommRing F] (x : SympVec F m) :
    SympVec F m →+ F where
  toFun := sympForm x; map_zero' := sympForm_zero_right x; map_add' := sympForm_add_right x

private def sympFormPairLin {F : Type*} {m : ℕ} [CommRing F] (x y : SympVec F m) :
    SympVec F m →+ F × F where
  toFun z := (sympForm x z, sympForm y z)
  map_zero' := Prod.ext (sympForm_zero_right x) (sympForm_zero_right y)
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add, sympForm_add_right]

private lemma sympFormLin_surjective {F : Type*} {m : ℕ} [Field F] {x : SympVec F m}
    (hx : x ≠ 0) : Function.Surjective (sympFormLin x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin m, x i ≠ (0, 0) := by by_contra! h; exact hx (funext h)
  let w : SympVec F m :=
    fun j ↦ if j = i then (if (x i).1 = 0 then (((x i).2)⁻¹, 0) else (0, ((x i).1)⁻¹)) else 0
  have hw : sympForm x w = 1 := by
    change sympForm x (fun j ↦ if j = i then _ else (0, 0)) = 1; rw [sympForm_eval_single]
    by_cases h1 : (x i).1 = 0
    · simp [h1, mul_inv_cancel₀ (fun h2 ↦ hi (Prod.ext h1 h2))]
    · simp [h1]
  exact fun a ↦ ⟨a • w, by change sympForm x (a • w) = a; rw [sympForm_smul_right, hw, mul_one]⟩

private lemma sympFormPairLin_surjective {F : Type*} {m : ℕ} [Field F] {x y : SympVec F m}
    (hx : x ≠ 0) (hind : ∀ c : F, c • x ≠ y) : Function.Surjective (sympFormPairLin x y) := by
  classical
  obtain ⟨w₁, hw₁⟩ := sympFormLin_surjective hx 1; change sympForm x w₁ = 1 at hw₁
  let α : F := sympForm y w₁
  have hs : ∀ u v : SympVec F m, ∀ c : F,
      sympForm u (v - c • w₁) = sympForm u v - c * sympForm u w₁ := fun u v c ↦ by
    rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul F (c • w₁), sympForm_smul_right,
      sympForm_smul_right]; ring
  have hex₂ : ∃ w₂ : SympVec F m, sympForm x w₂ = 0 ∧ sympForm y w₂ ≠ 0 := by
    by_contra! hall; refine hind α (sub_eq_zero.mp (sympForm_eq_zero_forall fun z ↦ ?_)).symm
    have hy0 := hall (z - sympForm x z • w₁) (by rw [hs, hw₁, mul_one, sub_self]); rw [hs] at hy0
    rw [sub_eq_add_neg, sympForm_add_left, ← neg_one_smul F (α • x), sympForm_smul_left,
      sympForm_smul_left, show sympForm y z = α * sympForm x z by
        dsimp [α]; linear_combination hy0]; ring
  obtain ⟨w₂, hw₂x, hw₂y⟩ := hex₂; intro ⟨s, t⟩
  refine ⟨s • w₁ + ((t - s * α) * (sympForm y w₂)⁻¹) • w₂, Prod.ext ?_ ?_⟩
  · change sympForm x _ = s; rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
      hw₁, hw₂x]; ring
  · change sympForm y _ = t; rw [sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
      mul_assoc, inv_mul_cancel₀ hw₂y, mul_one]; dsimp [α]; ring

end SymplecticSpace

section TraceAndFibers

/-- Absolute trace $\mathrm{tr}_2 : F \to \mathbb{Z}/2\mathbb{Z}$ on a field of char $2$. -/
noncomputable def tr₂ {F : Type*} [Field F] [CharP F 2] (a : F) : ZMod 2 :=
  let _ := ZMod.algebra F 2; Algebra.trace (ZMod 2) F a

/-- Definitional unfolding of `tr₂`. -/
theorem tr₂_def (F : Type*) [Field F] [CharP F 2] :
    (tr₂ (F := F)) = fun a ↦ let _ := ZMod.algebra F 2; Algebra.trace (ZMod 2) F a := by rfl

/-- Evaluation of `tr₂`. -/
@[grind =] theorem tr₂_apply {F : Type*} [Field F] [CharP F 2] (a : F) :
    tr₂ a = let _ := ZMod.algebra F 2; Algebra.trace (ZMod 2) F a := by rfl

/-- `tr₂` preserves zero. -/
@[simp] theorem tr₂_zero {F : Type*} [Field F] [CharP F 2] : tr₂ (0 : F) = 0 := by
  let _ := ZMod.algebra F 2; rw [tr₂_apply, map_zero]

/-- `tr₂` is additive. -/
theorem tr₂_add {F : Type*} [Field F] [CharP F 2] (a b : F) : tr₂ (a + b) = tr₂ a + tr₂ b := by
  let _ := ZMod.algebra F 2; rw [tr₂_apply, tr₂_apply, tr₂_apply, map_add]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl

private lemma tr₂_neg {F : Type*} [Field F] [CharP F 2] (a : F) : tr₂ (-a) = tr₂ a := by
  let _ := ZMod.algebra F 2; rw [tr₂_apply, map_neg, ← tr₂_apply]
  rcases zmod2_cases (tr₂ a) with h | h <;> rw [h] <;> rfl

private noncomputable def tr₂AddHom (F : Type*) [Field F] [CharP F 2] : F →+ ZMod 2 where
  toFun := tr₂; map_zero' := tr₂_zero; map_add' := tr₂_add

private noncomputable def tr₂PairAddHom (F : Type*) [Field F] [CharP F 2] (c : F) :
    F →+ ZMod 2 × ZMod 2 where
  toFun b := (tr₂ b, tr₂ (c * b)); map_zero' := by simp
  map_add' _ _ := by ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, tr₂_add]

/-- Every finite field of characteristic $2$ has surjective trace `tr₂ : F → ZMod 2`. -/
theorem tr₂_surjective {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Function.Surjective (tr₂ (F := F)) := by
  have hrc : ringChar F = 2 := ringChar.eq_iff.mpr inferInstance
  let alg : Algebra (ZMod (ringChar F)) F :=
    @ZMod.algebra F _ (ringChar F) (hrc.symm ▸ ‹CharP F 2›)
  obtain ⟨b, hb⟩ := @FiniteField.trace_to_zmod_nondegenerate F _ _ alg 1 one_ne_zero
  have hnd : tr₂ b ≠ 0 := fun h0 ↦ by
    rw [one_mul] at hb; rw [tr₂_apply] at h0; refine hb ?_
    have : ∀ {p q : ℕ} (a₁ : Algebra (ZMod p) F) (a₂ : Algebra (ZMod q) F), p = q →
        (@Algebra.trace (ZMod p) F _ _ a₁ b = 0 ↔ @Algebra.trace (ZMod q) F _ _ a₂ b = 0) := by
      rintro p _ a₁ a₂ rfl; obtain rfl : a₁ = a₂ := Subsingleton.elim _ _; rfl
    exact (this alg (ZMod.algebra F 2) hrc).mpr h0
  intro s; rcases zmod2_cases s with rfl | rfl
  · exact ⟨0, tr₂_zero⟩
  · exact ⟨b, (zmod2_cases (tr₂ b)).resolve_left hnd⟩

/-- For $c \notin \{0, 1\}$, `b ↦ (tr₂ b, tr₂ (c * b))` surjects onto `ZMod 2 × ZMod 2`. -/
theorem tr₂_pair_surjective {F : Type*} [Field F] [Finite F] [CharP F 2]
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Function.Surjective (fun b : F ↦ (tr₂ b, tr₂ (c * b))) := by
  obtain ⟨b₀, hb₀⟩ := tr₂_surjective (F := F) 1
  have hsub : ∀ x y : F, tr₂ (x - y) = tr₂ x + tr₂ y := fun x y ↦ by
    rw [sub_eq_add_neg, tr₂_add, tr₂_neg]
  have hnd : ∀ a : F, a ≠ 0 → ∃ b : F, tr₂ (a * b) = 1 := fun a ha ↦
    ⟨a⁻¹ * b₀, by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul, hb₀]⟩
  have h01 : ∃ b₁ : F, tr₂ b₁ = 0 ∧ tr₂ (c * b₁) = 1 := by
    by_contra! hall
    have hker : ∀ b : F, tr₂ b = 0 → tr₂ (c * b) = 0 :=
      fun b hb ↦ (zmod2_cases _).resolve_right (hall b hb)
    let lam := tr₂ (c * b₀)
    have hlam : ∀ b : F, tr₂ (c * b) = tr₂ b * lam := fun b ↦ by
      rcases zmod2_cases (tr₂ b) with hb | hb
      · rw [hb, zero_mul, hker b hb]
      · have hd := hker (b - b₀) (by rw [hsub, hb, hb₀]; rfl); rw [mul_sub, hsub] at hd
        rcases zmod2_cases (tr₂ (c * b)) with h1 | h1 <;> rcases zmod2_cases lam with h2 | h2 <;>
          simp_all [lam]
    rcases zmod2_cases lam with hl | hl
    · obtain ⟨b, hb⟩ := hnd c hc0; have := hlam b; rw [hl, mul_zero, hb] at this; cases this
    · obtain ⟨b, hb⟩ := hnd (c - 1) (sub_ne_zero.mpr hc1)
      have hs : tr₂ ((c - 1) * b) = tr₂ (c * b) + tr₂ b := by rw [sub_mul, one_mul, hsub]
      rw [hlam b, hl, mul_one, show tr₂ b + tr₂ b = 0 by
        rcases zmod2_cases (tr₂ b) with h | h <;> rw [h] <;> decide] at hs
      exact absurd (hs.symm.trans hb) (by decide)
  obtain ⟨b₁, hb₁0, hb₁1⟩ := h01; intro ⟨s₁, s₂⟩
  let u₁ : F := if s₁ = 0 then 0 else b₀
  let u₂ : F := if s₂ = tr₂ (c * u₁) then 0 else b₁
  refine ⟨u₁ + u₂, Prod.ext ?_ ?_⟩
  · have hu₁ : tr₂ u₁ = s₁ := by rcases zmod2_cases s₁ with rfl | rfl <;> simp [u₁, hb₀]
    have hu₂ : tr₂ u₂ = 0 := by by_cases h : s₂ = tr₂ (c * u₁) <;> simp [u₂, h, hb₁0]
    dsimp only; rw [tr₂_add, hu₁, hu₂, add_zero]
  · dsimp only; rw [mul_add, tr₂_add]; by_cases h : s₂ = tr₂ (c * u₁)
    · simp [u₂, h]
    · simp only [u₂, h, ↓reduceIte, hb₁1]
      rcases zmod2_cases s₂ with rfl | rfl <;>
        rcases zmod2_cases (tr₂ (c * u₁)) with ht | ht
      · exact absurd ht.symm h
      · rw [ht]; decide
      · rw [ht]; decide
      · exact absurd ht.symm h

private lemma card_fiber_of_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    (Finset.univ.filter fun x : G ↦ f x = y).card * Fintype.card H = Fintype.card G := by
  have hconst : ∀ z : H, (Finset.univ.filter fun x : G ↦ f x = z).card =
      (Finset.univ.filter fun x : G ↦ f x = 0).card := fun z ↦ by
    obtain ⟨x₀, rfl⟩ := hf z
    refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨u + x₀, by rw [map_add, hu, zero_add], add_sub_cancel_right u x₀⟩
  rw [show Fintype.card G = ∑ z : H, (Finset.univ.filter fun x : G ↦ f x = z).card by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x : G ↦ f x)
      (t := (Finset.univ : Finset H)) (fun _ _ ↦ Finset.mem_univ _)]]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hconst y, mul_comm]

private lemma exists_ne01 {F : Type*} [Field F] [Fintype F] (hF : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_le_two (a := (0 : F)) (b := 1)).trans_lt (by rw [Finset.card_univ]; omega))
  exact ⟨c, by simpa [not_or] using hc⟩

private lemma two_dvd_card (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    2 ∣ Fintype.card F := by
  have h := card_fiber_of_surj (tr₂AddHom F) tr₂_surjective 0; rw [ZMod.card] at h
  exact ⟨_, h.symm.trans (mul_comm _ 2)⟩

private lemma four_dvd_card (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hF : 4 ≤ Fintype.card F) : 4 ∣ Fintype.card F := by
  obtain ⟨c, hc0, hc1⟩ := exists_ne01 hF
  have h := card_fiber_of_surj (tr₂PairAddHom F c) (tr₂_pair_surjective hc0 hc1) (0, 0)
  rw [Fintype.card_prod, ZMod.card] at h; exact ⟨_, h.symm.trans (mul_comm _ 4)⟩

private lemma four_dvd_succ (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (hF : 4 ≤ Fintype.card F) : ∃ u : ℕ, Fintype.card F = 4 * u + 4 :=
  let ⟨t, ht⟩ := four_dvd_card F hF; ⟨t - 1, by omega⟩

private lemma card_filter_tr₂ (F : Type*) [Field F] [Fintype F] [CharP F 2] (s : ZMod 2) :
    (Finset.univ.filter fun a : F ↦ tr₂ a = s).card = Fintype.card F / 2 := by
  have h := card_fiber_of_surj (tr₂AddHom F) tr₂_surjective s; rw [ZMod.card] at h
  change (Finset.univ.filter fun a : F ↦ tr₂ a = s).card * 2 = Fintype.card F at h; omega

private lemma card_filter_tr₂_pair (F : Type*) [Field F] [Fintype F] [CharP F 2]
    {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (s₁ s₂ : ZMod 2) :
    (Finset.univ.filter fun a : F ↦ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂).card =
      Fintype.card F / 4 := by
  have h := card_fiber_of_surj (tr₂PairAddHom F c) (tr₂_pair_surjective hc0 hc1) (s₁, s₂)
  rw [Fintype.card_prod, ZMod.card] at h
  have h4 : (Finset.univ.filter fun a : F ↦ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂).card * 4 =
      Fintype.card F := by convert h using 3; ext a; simp [tr₂PairAddHom, Prod.ext_iff]
  omega

end TraceAndFibers

/-! ### Section 2: Symplectic-Trace Classes and Adjacency Matrices -/

section SymplecticTraceScheme

/-- The 5-class partition index in `Fin 5` on `SympVertex F m`: `0` (diagonal),
`1` (nonzero form of trace `0`), `2` (nonzero form of trace `1`),
`3` (non-collinear orthogonal), `4` (distinct collinear). -/
noncomputable def sympTraceClass (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (x y : SympVertex F m) : Fin 5 :=
  if x = y then 0 else if ∃ c : F, c • x.1 = y.1 then 4
  else if sympForm x.1 y.1 = 0 then 3 else if tr₂ (sympForm x.1 y.1) = 0 then 1 else 2

/-- Definitional unfolding of `sympTraceClass`. -/
theorem sympTraceClass_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (m : ℕ) : sympTraceClass F m = fun x y ↦
      if x = y then 0 else if ∃ c : F, c • x.1 = y.1 then 4
      else if sympForm x.1 y.1 = 0 then 3
      else if tr₂ (sympForm x.1 y.1) = 0 then 1 else 2 := by rfl

/-- Evaluation of `sympTraceClass`. -/
@[grind =] theorem sympTraceClass_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (x y : SympVertex F m) :
    sympTraceClass F m x y = if x = y then 0 else if ∃ c : F, c • x.1 = y.1 then 4
      else if sympForm x.1 y.1 = 0 then 3
      else if tr₂ (sympForm x.1 y.1) = 0 then 1 else 2 := by rfl

private lemma sympForm_eq_zero_of_smul {F : Type*} {m : ℕ} [Field F] [CharP F 2]
    {x y : SympVec F m} (h : ∃ c : F, c • x = y) : sympForm x y = 0 := by
  obtain ⟨c, rfl⟩ := h; rw [sympForm_smul_right, sympForm_self, mul_zero]

private lemma smul_symm {F : Type*} {m : ℕ} [Field F] {x y : SympVertex F m} :
    (∃ c : F, c • x.1 = y.1) ↔ (∃ c : F, c • y.1 = x.1) := by
  constructor <;> rintro ⟨c, hc⟩
  · exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ fun h0 ↦
      y.2 (by rw [← hc, h0, zero_smul]), one_smul]⟩
  · exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ fun h0 ↦
      x.2 (by rw [← hc, h0, zero_smul]), one_smul]⟩

/-- Characterization of class `0` (diagonal). -/
@[simp] theorem sympTraceClass_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) : sympTraceClass F m x y = 0 ↔ x = y := by
  rw [sympTraceClass_apply]; split_ifs <;> simp_all

/-- Characterization of class `4` (distinct collinear vertices). -/
@[simp] theorem sympTraceClass_eq_four_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) :
    sympTraceClass F m x y = 4 ↔ x ≠ y ∧ ∃ c : F, c • x.1 = y.1 := by
  rw [sympTraceClass_apply]; split_ifs <;> simp_all

/-- Characterization of class `3` (non-collinear orthogonal vertices). -/
@[simp] theorem sympTraceClass_eq_three_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) :
    sympTraceClass F m x y = 3 ↔ (¬∃ c : F, c • x.1 = y.1) ∧ sympForm x.1 y.1 = 0 := by
  rw [sympTraceClass_apply]; split_ifs with h1 h2 h3 h4
  · subst h1; exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn ⟨1, one_smul _ _⟩).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn h2).elim⟩
  · exact ⟨fun _ ↦ ⟨h2, h3⟩, fun _ ↦ rfl⟩
  all_goals exact ⟨fun h ↦ False.elim (by cases h), fun ⟨_, h⟩ ↦ (h3 h).elim⟩

/-- Characterization of class `1` (nonzero form of trace `0`). -/
@[simp] theorem sympTraceClass_eq_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) :
    sympTraceClass F m x y = 1 ↔ sympForm x.1 y.1 ≠ 0 ∧ tr₂ (sympForm x.1 y.1) = 0 := by
  rw [sympTraceClass_apply]; split_ifs with h1 h2 h3 h4
  · subst h1; exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn (sympForm_self x.1)).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn (sympForm_eq_zero_of_smul h2)).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn h3).elim⟩
  · exact ⟨fun _ ↦ ⟨h3, h4⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨_, ht⟩ ↦ (h4 ht).elim⟩

/-- Characterization of class `2` (nonzero form of trace `1`). -/
@[simp] theorem sympTraceClass_eq_two_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) :
    sympTraceClass F m x y = 2 ↔ sympForm x.1 y.1 ≠ 0 ∧ tr₂ (sympForm x.1 y.1) = 1 := by
  rw [sympTraceClass_apply]; split_ifs with h1 h2 h3 h4
  · subst h1; exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn (sympForm_self x.1)).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn (sympForm_eq_zero_of_smul h2)).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨hn, _⟩ ↦ (hn h3).elim⟩
  · exact ⟨fun h ↦ False.elim (by cases h), fun ⟨_, ht⟩ ↦ absurd (h4.symm.trans ht) (by decide)⟩
  · exact ⟨fun _ ↦ ⟨h3, (zmod2_cases _).resolve_left h4⟩, fun _ ↦ rfl⟩

private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

/-- Symmetry of the class function `sympTraceClass`. -/
theorem sympTraceClass_symm {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (x y : SympVertex F m) : sympTraceClass F m x y = sympTraceClass F m y x := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 5, sympTraceClass F m x y = c := ⟨_, rfl⟩
  rw [hc]; symm; rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
  · exact (sympTraceClass_eq_zero_iff y x).mpr ((sympTraceClass_eq_zero_iff x y).mp hc).symm
  · rw [sympTraceClass_eq_one_iff, sympForm_symm]; exact (sympTraceClass_eq_one_iff x y).mp hc
  · rw [sympTraceClass_eq_two_iff, sympForm_symm]; exact (sympTraceClass_eq_two_iff x y).mp hc
  · rw [sympTraceClass_eq_three_iff, smul_symm, sympForm_symm]
    exact (sympTraceClass_eq_three_iff x y).mp hc
  · rw [sympTraceClass_eq_four_iff, ne_comm, smul_symm]
    exact (sympTraceClass_eq_four_iff x y).mp hc

/-- Adjacency matrices $A_0, \dots, A_4$ of the 4-class symplectic-trace scheme. -/
noncomputable def sympTraceAdj (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (i : Fin 5) : Matrix (SympVertex F m) (SympVertex F m) ℂ :=
  relAdjMatrix ℂ {p | sympTraceClass F m p.1 p.2 = i}

/-- Definitional unfolding of `sympTraceAdj`. -/
theorem sympTraceAdj_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (m : ℕ) :
    sympTraceAdj F m = fun i ↦ relAdjMatrix ℂ {p | sympTraceClass F m p.1 p.2 = i} := by rfl

/-- Entrywise evaluation of `sympTraceAdj`. -/
@[simp, grind =] theorem sympTraceAdj_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (i : Fin 5) (x y : SympVertex F m) :
    sympTraceAdj F m i x y = if sympTraceClass F m x y = i then 1 else 0 := by
  rw [sympTraceAdj_def]; change relAdjMatrix ℂ {p | sympTraceClass F m p.1 p.2 = i} x y = _
  by_cases h : sympTraceClass F m x y = i <;> simp [h]

/-- Characterization of `1`-entries of `sympTraceAdj`. -/
theorem sympTraceAdj_apply_eq_one_iff (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (i : Fin 5) (x y : SympVertex F m) :
    sympTraceAdj F m i x y = 1 ↔ sympTraceClass F m x y = i := by
  rw [sympTraceAdj_apply]; split_ifs with h <;> simp [h]

end SymplecticTraceScheme

/-! ### Section 3: Valencies, Intersection Numbers, and Association Scheme Proof -/

section ValencyAndIntersection

/-- Closed-form valencies $k_0, \dots, k_4$ of the 4-class symplectic-trace scheme. -/
def sympTraceValency (q m : ℕ) (i : Fin 5) : ℕ :=
  ![1, (q - 2) * q ^ (2 * m - 1) / 2, q ^ (2 * m) / 2, q * (q ^ (2 * m - 2) - 1), q - 2] i

/-- Definitional unfolding of `sympTraceValency`. -/
theorem sympTraceValency_def (q m : ℕ) : sympTraceValency q m =
    ![1, (q - 2) * q ^ (2 * m - 1) / 2, q ^ (2 * m) / 2, q * (q ^ (2 * m - 2) - 1), q - 2] :=
  by rfl

/-- Evaluation of `sympTraceValency`. -/
@[simp, grind =] theorem sympTraceValency_apply (q m : ℕ) (i : Fin 5) : sympTraceValency q m i =
    ![1, (q - 2) * q ^ (2 * m - 1) / 2, q ^ (2 * m) / 2, q * (q ^ (2 * m - 2) - 1), q - 2] i :=
  by rfl

/-- Closed-form intersection numbers $p_{i,j}^k$ (entry `(j, k)` of $B_i$, matching
the repaired tables $B_0, \dots, B_4$). -/
def sympTraceIntersection (q m : ℕ) (i j k : Fin 5) : ℕ :=
  let a := q ^ (2 * m - 2); let b := q ^ (2 * m - 1); let c := q ^ (2 * m)
  match i with
  | 0 => if j = k then 1 else 0
  | 1 => ![ ![0, 1, 0, 0, 0],
    ![(q - 2) * b / 2, (q - 2) ^ 2 * a / 4, (q - 2) ^ 2 * a / 4,
      (q - 2) ^ 2 * a / 4, (q - 4) * b / 4],
    ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
    ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
    ![0, (q - 4) / 2, (q - 2) / 2, 0, 0] ] j k
  | 2 => ![ ![0, 0, 1, 0, 0],
    ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
    ![c / 2, c / 4, c / 4, c / 4, c / 4],
    ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
    ![0, q / 2, (q - 2) / 2, 0, 0] ] j k
  | 3 => ![ ![0, 0, 0, 1, 0],
    ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
    ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
    ![q * (a - 1), a - 1, a - 1, a - 2 * q + 1, q * (a - 1)],
    ![0, 0, 0, q - 2, 0] ] j k
  | 4 => ![ ![0, 0, 0, 0, 1],
    ![0, (q - 4) / 2, (q - 2) / 2, 0, 0],
    ![0, q / 2, (q - 2) / 2, 0, 0],
    ![0, 0, 0, q - 2, 0],
    ![q - 2, 0, 0, 0, q - 3] ] j k

/-- Definitional unfolding of `sympTraceIntersection`. -/
theorem sympTraceIntersection_def (q m : ℕ) :
    sympTraceIntersection q m = fun i j k ↦
      let a := q ^ (2 * m - 2); let b := q ^ (2 * m - 1); let c := q ^ (2 * m)
      match i with
      | 0 => if j = k then 1 else 0
      | 1 => ![ ![0, 1, 0, 0, 0],
        ![(q - 2) * b / 2, (q - 2) ^ 2 * a / 4, (q - 2) ^ 2 * a / 4,
          (q - 2) ^ 2 * a / 4, (q - 4) * b / 4],
        ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
        ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
        ![0, (q - 4) / 2, (q - 2) / 2, 0, 0] ] j k
      | 2 => ![ ![0, 0, 1, 0, 0],
        ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
        ![c / 2, c / 4, c / 4, c / 4, c / 4],
        ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
        ![0, q / 2, (q - 2) / 2, 0, 0] ] j k
      | 3 => ![ ![0, 0, 0, 1, 0],
        ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
        ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
        ![q * (a - 1), a - 1, a - 1, a - 2 * q + 1, q * (a - 1)],
        ![0, 0, 0, q - 2, 0] ] j k
      | 4 => ![ ![0, 0, 0, 0, 1],
        ![0, (q - 4) / 2, (q - 2) / 2, 0, 0],
        ![0, q / 2, (q - 2) / 2, 0, 0],
        ![0, 0, 0, q - 2, 0],
        ![q - 2, 0, 0, 0, q - 3] ] j k := by rfl

/-- Entrywise evaluation of `sympTraceIntersection`. -/
@[simp, grind =] theorem sympTraceIntersection_apply (q m : ℕ) (i j k : Fin 5) :
    sympTraceIntersection q m i j k =
      let a := q ^ (2 * m - 2); let b := q ^ (2 * m - 1); let c := q ^ (2 * m)
      match i with
      | 0 => if j = k then 1 else 0
      | 1 => ![ ![0, 1, 0, 0, 0],
        ![(q - 2) * b / 2, (q - 2) ^ 2 * a / 4, (q - 2) ^ 2 * a / 4,
          (q - 2) ^ 2 * a / 4, (q - 4) * b / 4],
        ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
        ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
        ![0, (q - 4) / 2, (q - 2) / 2, 0, 0] ] j k
      | 2 => ![ ![0, 0, 1, 0, 0],
        ![0, (q - 2) * b / 4, (q - 2) * b / 4, (q - 2) * b / 4, c / 4],
        ![c / 2, c / 4, c / 4, c / 4, c / 4],
        ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
        ![0, q / 2, (q - 2) / 2, 0, 0] ] j k
      | 3 => ![ ![0, 0, 0, 1, 0],
        ![0, (q - 2) * (a - 1) / 2, (q - 2) * (a - 1) / 2, (q - 2) * a / 2, 0],
        ![0, q * (a - 1) / 2, q * (a - 1) / 2, b / 2, 0],
        ![q * (a - 1), a - 1, a - 1, a - 2 * q + 1, q * (a - 1)],
        ![0, 0, 0, q - 2, 0] ] j k
      | 4 => ![ ![0, 0, 0, 0, 1],
        ![0, (q - 4) / 2, (q - 2) / 2, 0, 0],
        ![0, q / 2, (q - 2) / 2, 0, 0],
        ![0, 0, 0, q - 2, 0],
        ![q - 2, 0, 0, 0, q - 3] ] j k := by rfl

private lemma sympTraceIntersection_comm (q m : ℕ) (i j k : Fin 5) :
    sympTraceIntersection q m i j k = sympTraceIntersection q m j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private lemma collinear_coeff_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} {x y : SympVertex F m} (h : sympTraceClass F m x y = 4) :
    ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ c • x.1 = y.1 := by
  rw [sympTraceClass_eq_four_iff] at h; obtain ⟨c, hc⟩ := h.2
  exact ⟨c, fun h0 ↦ y.2 (by rw [← hc, h0, zero_smul]),
    fun h1 ↦ h.1 (Subtype.ext (by rw [← hc, h1, one_smul])), hc⟩

private lemma card_filter_comp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (π : α → β) (P : β → Prop) [DecidablePred P] [DecidablePred fun a ↦ P (π a)]
    (C : ℕ) (h : ∀ b, P b → (Finset.univ.filter fun a : α ↦ π a = b).card = C) :
    (Finset.univ.filter fun a : α ↦ P (π a)).card = (Finset.univ.filter P).card * C := by
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ.filter P)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
  have ht : ∀ b ∈ Finset.univ.filter P,
      ((Finset.univ.filter fun a : α ↦ P (π a)).filter fun a ↦ π a = b).card = C := by
    intro b hb; rw [← h b (Finset.mem_filter.mp hb).2]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ha.2, fun ha ↦ ⟨ha ▸ (Finset.mem_filter.mp hb).2, ha⟩⟩
  rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]

private lemma card_filter_sympForm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) {x : SympVec F m} (hx : x ≠ 0) (a : F) :
    (Finset.univ.filter fun z : SympVec F m ↦ sympForm x z = a).card =
      Fintype.card F ^ (2 * m - 1) := by
  have h := card_fiber_of_surj (sympFormLin x) (sympFormLin_surjective hx) a
  rw [card_sympVec, show 2 * m = (2 * m - 1) + 1 by omega, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos h

private lemma card_filter_sympFormPair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 2 ≤ m) {x y : SympVec F m} (hx : x ≠ 0) (hind : ∀ c : F, c • x ≠ y)
    (a b : F) :
    (Finset.univ.filter fun z : SympVec F m ↦ sympForm x z = a ∧ sympForm y z = b).card =
      Fintype.card F ^ (2 * m - 2) := by
  have h := card_fiber_of_surj (sympFormPairLin x y) (sympFormPairLin_surjective hx hind) (a, b)
  rw [card_sympVec, Fintype.card_prod, ← sq, show 2 * m = (2 * m - 2) + 2 by omega, pow_add] at h
  rw [show (Finset.univ.filter fun z : SympVec F m ↦ sympForm x z = a ∧ sympForm y z = b) =
      Finset.univ.filter fun z : SympVec F m ↦ sympFormPairLin x y z = (a, b) by
    ext z; simp [sympFormPairLin, Prod.ext_iff]]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos Fintype.card_pos 2) h

private lemma card_filter_sympFormPair_prod {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 2 ≤ m) {x y : SympVec F m} (hx : x ≠ 0) (hind : ∀ c : F, c • x ≠ y)
    (P Q : F → Prop) [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter fun z : SympVec F m ↦ P (sympForm x z) ∧ Q (sympForm y z)).card =
      (Finset.univ.filter P).card * (Finset.univ.filter Q).card *
        Fintype.card F ^ (2 * m - 2) := by
  classical
  have h := card_filter_comp (fun z : SympVec F m ↦ (sympForm x z, sympForm y z))
    (fun p : F × F ↦ P p.1 ∧ Q p.2) _ (fun ⟨a, b⟩ _ ↦ card_filter_sympFormPair hm hx hind a b)
  dsimp only at h
  rw [h, show Finset.univ.filter (fun p : F × F ↦ P p.1 ∧ Q p.2) =
      Finset.univ.filter P ×ˢ Finset.univ.filter Q by ext ⟨a, b⟩; simp [Finset.mem_product],
    Finset.card_product]

private lemma card_filter_ne_zero_tr₂ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (s : ZMod 2) :
    (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s).card =
      if s = 0 then (Fintype.card F - 2) / 2 else Fintype.card F / 2 := by
  have h2 := two_dvd_card F; rcases zmod2_cases s with rfl | rfl
  · rw [show (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = 0) =
        (Finset.univ.filter fun a : F ↦ tr₂ a = 0).erase 0 by ext a; simp,
      Finset.card_erase_of_mem (by simp), card_filter_tr₂]; simp only [↓reduceIte]; omega
  · rw [show (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = 1) =
        Finset.univ.filter fun a : F ↦ tr₂ a = 1 by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro h rfl; rw [tr₂_zero] at h; exact False.elim (by cases h), card_filter_tr₂]
    simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]

private lemma card_filter_ne_zero_ne_tr₂ {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {α : F} (hα : α ≠ 0) (s s₀ : ZMod 2) (hαs : tr₂ α = s₀) :
    (Finset.univ.filter fun u : F ↦ u ≠ 0 ∧ u ≠ α ∧ tr₂ u = s).card =
      if s = 0 then (if s₀ = 0 then (Fintype.card F - 4) / 2 else (Fintype.card F - 2) / 2)
      else (if s₀ = 0 then Fintype.card F / 2 else (Fintype.card F - 2) / 2) := by
  have h2 := two_dvd_card F; let S := Finset.univ.filter fun u : F ↦ tr₂ u = s
  have hS : S.card = Fintype.card F / 2 := card_filter_tr₂ F s
  have h0m : (0 : F) ∈ S ↔ s = 0 := by simp [S, eq_comm]
  have hαm : α ∈ S ↔ s₀ = s := by simp [S, hαs]
  rw [show (Finset.univ.filter fun u : F ↦ u ≠ 0 ∧ u ≠ α ∧ tr₂ u = s) = (S.erase 0).erase α by
    ext u; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto]
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases s₀ with rfl | rfl
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hα, hαm.mpr rfl⟩),
      Finset.card_erase_of_mem (h0m.mpr rfl), hS]; simp; omega
  · rw [Finset.erase_eq_of_notMem (by simp [Finset.mem_erase, hαm]),
      Finset.card_erase_of_mem (h0m.mpr rfl), hS]; simp; omega
  · rw [Finset.erase_eq_of_notMem (by simp [Finset.mem_erase, hαm]),
      Finset.erase_eq_of_notMem (by simp [h0m]), hS]; simp
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hα, hαm.mpr rfl⟩),
      Finset.erase_eq_of_notMem (by simp [h0m]), hS]; simp; omega

private lemma card_filter_ne_zero_tr₂_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {c : F} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (s₁ s₂ : ZMod 2) :
    (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂).card =
      if s₁ = 0 ∧ s₂ = 0 then Fintype.card F / 4 - 1 else Fintype.card F / 4 := by
  split_ifs with hs
  · obtain ⟨rfl, rfl⟩ := hs
    rw [show (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = 0 ∧ tr₂ (c * a) = 0) =
        (Finset.univ.filter fun a : F ↦ tr₂ a = 0 ∧ tr₂ (c * a) = 0).erase 0 by ext a; simp,
      Finset.card_erase_of_mem (by simp), card_filter_tr₂_pair F hc0 hc1 0 0]
  · rw [show (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂) =
        Finset.univ.filter fun a : F ↦ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂ by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨h1, h2⟩ rfl; rw [tr₂_zero] at h1; rw [mul_zero, tr₂_zero] at h2
      exact hs ⟨h1.symm, h2.symm⟩, card_filter_tr₂_pair F hc0 hc1 s₁ s₂]

private lemma card_filter_mul_ne01 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {α : F} (hα : α ≠ 0) (s : ZMod 2) :
    (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1 ∧ tr₂ (a * α) = s).card =
      (Finset.univ.filter fun u : F ↦ u ≠ 0 ∧ u ≠ α ∧ tr₂ u = s).card := by
  refine Finset.card_bij (fun a _ ↦ a * α) ?_ (fun _ _ _ _ h ↦ mul_right_cancel₀ hα h) ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨mul_ne_zero ha.1 hα,
      fun h ↦ ha.2.1 (mul_right_cancel₀ hα (h.trans (one_mul α).symm)), ha.2.2⟩
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u * α⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hu.1 (inv_ne_zero hα),
      fun h ↦ hu.2.1 ?_, by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]; exact hu.2.2⟩,
      by rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]⟩
    have := congr_arg (· * α) h; rwa [mul_assoc, inv_mul_cancel₀ hα, mul_one, one_mul] at this

private def sympTracePred {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (u v : SympVec F m) (i : Fin 5) : Prop :=
  match i with
  | 0 => u = v | 4 => u ≠ v ∧ ∃ c : F, c • u = v
  | 3 => (¬∃ c : F, c • u = v) ∧ sympForm u v = 0
  | 1 => sympForm u v ≠ 0 ∧ tr₂ (sympForm u v) = 0
  | 2 => sympForm u v ≠ 0 ∧ tr₂ (sympForm u v) = 1

private lemma sympTracePred_one_two {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    (s : ZMod 2) (u v : SympVec F m) :
    sympTracePred u v (if s = 0 then 1 else 2) ↔ sympForm u v ≠ 0 ∧ tr₂ (sympForm u v) = s := by
  rcases zmod2_cases s with rfl | rfl <;> simp [sympTracePred]

private lemma sympTraceClass_eq_iff_pred {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) (i : Fin 5) :
    sympTraceClass F m x y = i ↔ sympTracePred x.1 y.1 i := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact (sympTraceClass_eq_zero_iff x y).trans Subtype.ext_iff
  · exact sympTraceClass_eq_one_iff x y
  · exact sympTraceClass_eq_two_iff x y
  · exact sympTraceClass_eq_three_iff x y
  · simp [sympTraceClass_eq_four_iff, sympTracePred, Subtype.ext_iff]

private lemma card_pair_eq_vec {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) (i j : Fin 5)
    [DecidablePred fun z : SympVec F m ↦ z ≠ 0 ∧ sympTracePred x.1 z i ∧ sympTracePred z y.1 j] :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = i ∧ sympTraceClass F m z y = j).card =
      (Finset.univ.filter fun z : SympVec F m ↦
        z ≠ 0 ∧ sympTracePred x.1 z i ∧ sympTracePred z y.1 j).card := by
  classical
  refine Finset.card_bij (fun z _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sympTraceClass_eq_iff_pred] at hz ⊢; exact ⟨z.2, hz.1, hz.2⟩
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact ⟨⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (sympTraceClass_eq_iff_pred _ _ _).mpr hz.2.1,
      (sympTraceClass_eq_iff_pred _ _ _).mpr hz.2.2⟩, rfl⟩

private lemma sympTraceClass_nonempty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) (i : Fin 5) :
    ∃ p : SympVertex F m × SympVertex F m, sympTraceClass F m p.1 p.2 = i := by
  classical
  let x₀v : SympVec F m := fun k ↦ if k.1 = 0 then (1, 0) else (0, 0)
  have hx₀ : x₀v ≠ 0 := fun h ↦ by have := congr_fun h ⟨0, by omega⟩; simp [x₀v] at this
  let x₀ : SympVertex F m := ⟨x₀v, hx₀⟩
  let y₀ : F → F → SympVec F m := fun a b k ↦
    if k.1 = 0 then (0, a) else if k.1 = 1 then (b, 0) else (0, 0)
  have hform : ∀ a b : F, sympForm x₀v (y₀ a b) = a := fun a b ↦ by
    rw [sympForm_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [x₀v, y₀]
    · intro k _ hk; simp [x₀v, show k.1 ≠ 0 from fun h0 ↦ hk (Fin.ext h0)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hy0_ne : ∀ a : F, a ≠ 0 → y₀ a 0 ≠ 0 := fun a ha h ↦
    ha (by have := congr_fun h ⟨0, by omega⟩; simpa [y₀] using this)
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(x₀, x₀), (sympTraceClass_eq_zero_iff x₀ x₀).mpr rfl⟩
  · have hp : 0 < (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = 0).card := by
      rw [card_filter_ne_zero_tr₂ (F := F) 0]; simp only [↓reduceIte]; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨(x₀, ⟨y₀ a 0, hy0_ne a ha.1⟩), (sympTraceClass_eq_one_iff _ _).mpr
      (by rw [show sympForm x₀.1 (y₀ a 0) = a from hform a 0]; exact ha)⟩
  · obtain ⟨a, ha⟩ := tr₂_surjective (F := F) 1
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, tr₂_zero] at ha; cases ha
    exact ⟨(x₀, ⟨y₀ a 0, hy0_ne a ha0⟩), (sympTraceClass_eq_two_iff _ _).mpr
      (by rw [show sympForm x₀.1 (y₀ a 0) = a from hform a 0]; exact ⟨ha0, ha⟩)⟩
  · have hy : y₀ 0 1 ≠ 0 := fun h ↦ by have := congr_fun h ⟨1, by omega⟩; simp [y₀] at this
    have hn : ¬∃ c : F, c • x₀v = y₀ 0 1 := fun ⟨c, hc⟩ ↦ by
      have := congr_fun hc ⟨1, by omega⟩; simp [x₀v, y₀] at this
    exact ⟨(x₀, ⟨y₀ 0 1, hy⟩), (sympTraceClass_eq_three_iff _ _).mpr ⟨hn, hform 0 1⟩⟩
  · obtain ⟨c, hc0, hc1⟩ := exists_ne01 hF
    exact ⟨(x₀, ⟨c • x₀v, smul_ne_zero hc0 hx₀⟩), (sympTraceClass_eq_four_iff _ _).mpr
      ⟨fun heq ↦ hc1 (smul_left_injective F hx₀ (by simpa using congr_arg Subtype.val heq.symm)),
        ⟨c, rfl⟩⟩⟩

private lemma card_pair_zero_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (x y : SympVertex F m) (j k : Fin 5) (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = 0 ∧ sympTraceClass F m z y = j).card =
      sympTraceIntersection (Fintype.card F) m 0 j k := by
  simp only [sympTraceClass_eq_zero_iff]; by_cases hjk : j = k
  · subst hjk; rw [show (Finset.univ.filter fun z : SympVertex F m ↦
      x = z ∧ sympTraceClass F m z y = j) = {x} by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h.symm ▸ hk⟩⟩, Finset.card_singleton]
    simp [sympTraceIntersection]
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ h ↦
      hjk ((h.1 ▸ h.2).symm.trans hk))]; simp [sympTraceIntersection, hjk]

private lemma card_pair_four_left {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (x y : SympVertex F m)
    {j k : Fin 5} (hj : j ≠ 0) (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = 4 ∧ sympTraceClass F m z y = j).card =
      sympTraceIntersection (Fintype.card F) m 4 j k := by
  classical
  let Fp (j' : Fin 5) := Finset.univ.filter fun a : F ↦
    a ≠ 0 ∧ a ≠ 1 ∧ sympTracePred (a • x.1) y.1 j'
  rw [card_pair_eq_vec, show (Finset.univ.filter fun z : SympVec F m ↦
      z ≠ 0 ∧ sympTracePred x.1 z 4 ∧ sympTracePred z y.1 j).card = (Fp j).card by
    refine (Finset.card_bij (fun a _ ↦ a • x.1) ?_
      (fun _ _ _ _ h ↦ smul_left_injective F x.2 h) ?_).symm
    · intro a ha; simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨smul_ne_zero ha.1 x.2, ⟨fun heq ↦ ha.2.1
        (smul_left_injective F x.2 ((one_smul F x.1).trans heq)).symm, ⟨a, rfl⟩⟩, ha.2.2⟩
    · intro z hz; obtain ⟨hz0, ⟨hne, c, hc⟩, hzy⟩ := (Finset.mem_filter.mp hz).2
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h0 ↦ hz0 (by rw [← hc, h0, zero_smul]),
        fun h1 ↦ hne (by rw [← hc, h1, one_smul]), hc.symm ▸ hzy⟩, hc⟩]
  have h4smul : ∀ a : F, a ≠ 0 → ((∃ c : F, c • (a • x.1) = y.1) ↔ ∃ c : F, c • x.1 = y.1) :=
    fun a ha ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨c * a, by rwa [mul_smul]⟩,
      fun ⟨c, hc⟩ ↦ ⟨c * a⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one, hc]⟩⟩
  have hempty : ∀ j', (∀ a : F, a ≠ 0 → a ≠ 1 → ¬sympTracePred (a • x.1) y.1 j') →
      (Fp j').card = 0 := fun j' h ↦
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ha ↦ h a ha.1 ha.2.1 ha.2.2)
  have hcard2 : (Finset.univ \ ({0, 1} : Finset F)).card = Fintype.card F - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair zero_ne_one]
  have h12 : ∀ s : ZMod 2, (Fp (if s = 0 then 1 else 2)).card =
      sympTraceIntersection (Fintype.card F) m 4 (if s = 0 then 1 else 2) k := by
    intro s; have hq4 := four_dvd_card F hF
    have h0 : sympForm x.1 y.1 = 0 → (Fp (if s = 0 then 1 else 2)).card = 0 := fun hz ↦
      hempty _ fun a _ _ h ↦ by
        rw [sympTracePred_one_two, sympForm_smul_left, hz, mul_zero] at h; exact h.1 rfl
    have hnz : ∀ s₀ : ZMod 2, sympForm x.1 y.1 ≠ 0 → tr₂ (sympForm x.1 y.1) = s₀ →
        (Fp (if s = 0 then 1 else 2)).card = sympTraceIntersection (Fintype.card F) m 4
          (if s = 0 then 1 else 2) (if s₀ = 0 then 1 else 2) := fun s₀ hα hαs ↦ by
      rw [show Fp (if s = 0 then 1 else 2) =
          Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ a ≠ 1 ∧ tr₂ (a * sympForm x.1 y.1) = s by
        ext a; simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and, sympTracePred_one_two,
          sympForm_smul_left]
        exact and_congr_right fun ha ↦ and_congr_right fun _ ↦ and_iff_right (mul_ne_zero ha hα),
        card_filter_mul_ne01 hα s, card_filter_ne_zero_ne_tr₂ hα s s₀ hαs]
      rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases s₀ with rfl | rfl <;> rfl
    rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · rw [sympTraceClass_eq_zero_iff] at hk; subst hk; rw [h0 (sympForm_self x.1)]
      rcases zmod2_cases s with rfl | rfl <;> rfl
    · rw [sympTraceClass_eq_one_iff] at hk; exact hnz 0 hk.1 hk.2
    · rw [sympTraceClass_eq_two_iff] at hk; exact hnz 1 hk.1 hk.2
    · rw [sympTraceClass_eq_three_iff] at hk; rw [h0 hk.2]
      rcases zmod2_cases s with rfl | rfl <;> rfl
    · rw [sympTraceClass_eq_four_iff] at hk; rw [h0 (sympForm_eq_zero_of_smul hk.2)]
      rcases zmod2_cases s with rfl | rfl <;> rfl
  rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl
  · exact (hj rfl).elim
  · simpa using h12 0
  · simpa using h12 1
  · have h3 : ∀ a : F, a ≠ 0 → (sympTracePred (a • x.1) y.1 3 ↔ sympTraceClass F m x y = 3) :=
      fun a ha ↦ by
        rw [sympTraceClass_eq_three_iff]
        dsimp only [sympTracePred]
        rw [h4smul a ha, sympForm_smul_left, mul_eq_zero, or_iff_right ha]
    by_cases hk3 : k = 3
    · subst hk3; rw [show Fp 3 = Finset.univ \ ({0, 1} : Finset F) by
        ext a; simp only [Fp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, (h3 a h1).mpr hk⟩⟩, hcard2]
      rfl
    · rw [hempty _ fun a ha _ h ↦ hk3 (hk.symm.trans ((h3 a ha).mp h))]
      rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> first | exact (hk3 rfl).elim | rfl
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
    · rw [sympTraceClass_eq_zero_iff] at hk; subst hk
      rw [show Fp 4 = Finset.univ \ ({0, 1} : Finset F) by
        ext a; simp only [Fp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or]; dsimp only [sympTracePred]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2,
          fun heq ↦ h2 (smul_left_injective F x.2 (heq.trans (one_smul F x.1).symm)),
          ⟨a⁻¹, by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]⟩⟩⟩, hcard2]; rfl
    · rw [sympTraceClass_eq_one_iff] at hk
      rw [hempty _ fun a ha _ h ↦ by
        dsimp only [sympTracePred] at h
        exact hk.1 (sympForm_eq_zero_of_smul ((h4smul a ha).mp h.2))]; rfl
    · rw [sympTraceClass_eq_two_iff] at hk
      rw [hempty _ fun a ha _ h ↦ by
        dsimp only [sympTracePred] at h
        exact hk.1 (sympForm_eq_zero_of_smul ((h4smul a ha).mp h.2))]; rfl
    · rw [sympTraceClass_eq_three_iff] at hk
      rw [hempty _ fun a ha _ h ↦ by
        dsimp only [sympTracePred] at h
        exact hk.1 ((h4smul a ha).mp h.2)]; rfl
    · obtain ⟨c₀, hc₀0, hc₀1, hc₀⟩ := collinear_coeff_ne hk
      have hcard3 : ({0, 1, c₀} : Finset F).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc₀0.symm]),
          Finset.card_insert_of_notMem (by simp [hc₀1.symm]), Finset.card_singleton]
      rw [show Fp 4 = Finset.univ \ ({0, 1, c₀} : Finset F) by
        ext a; simp only [Fp, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or]; dsimp only [sympTracePred]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun hac ↦ h3.1 (by rw [hac, hc₀])⟩,
          fun ⟨h1, h2, hac⟩ ↦ ⟨h1, h2, fun heq ↦ hac (smul_left_injective F x.2
            (heq.trans hc₀.symm)), (h4smul a h1).mpr ⟨c₀, hc₀⟩⟩⟩,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard3]; rfl

private lemma card_pair_one_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m)
    (x y : SympVertex F m) (s₁ s₂ : ZMod 2) (k : Fin 5) (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = (if s₁ = 0 then 1 else 2) ∧
        sympTraceClass F m z y = (if s₂ = 0 then 1 else 2)).card =
      sympTraceIntersection (Fintype.card F) m
        (if s₁ = 0 then 1 else 2) (if s₂ = 0 then 1 else 2) k := by
  classical
  obtain ⟨u, hu⟩ := four_dvd_succ F hF
  have hq2 : 4 * u + 4 - 2 = 4 * u + 2 := by omega
  have hq4 : 4 * u + 4 - 4 = 4 * u := by omega
  have hb_eq : (4 * u + 4) ^ (2 * m - 1) = (4 * u + 4) ^ (2 * m - 2) * (4 * u + 4) := by
    rw [← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hc_eq : (4 * u + 4) ^ (2 * m) = (4 * u + 4) ^ (2 * m - 1) * (4 * u + 4) := by
    rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
  have hc_eq2 : (4 * u + 4) ^ (2 * m) = (4 * u + 4) ^ (2 * m - 2) * (4 * u + 4) ^ 2 := by
    rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega]
  let P : SympVec F m → Prop := fun z ↦
    (sympForm x.1 z ≠ 0 ∧ tr₂ (sympForm x.1 z) = s₁) ∧
      (sympForm y.1 z ≠ 0 ∧ tr₂ (sympForm y.1 z) = s₂)
  rw [card_pair_eq_vec, show (Finset.univ.filter fun z : SympVec F m ↦ z ≠ 0 ∧
      sympTracePred x.1 z (if s₁ = 0 then 1 else 2) ∧
        sympTracePred z y.1 (if s₂ = 0 then 1 else 2)) = Finset.univ.filter P by
    ext z; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, sympTracePred_one_two,
      sympForm_symm z y.1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ h.1.1 (by rw [h0, sympForm_zero_right]), h⟩⟩]
  have hcol : ∀ c : F, c ≠ 0 → c • x.1 = y.1 → (Finset.univ.filter P).card =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂).card *
        Fintype.card F ^ (2 * m - 1) := fun c hc0 hc ↦ by
    rw [show Finset.univ.filter P = Finset.univ.filter fun z : SympVec F m ↦
        (fun a : F ↦ a ≠ 0 ∧ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂) (sympForm x.1 z) by
      ext z; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ← hc, sympForm_smul_left]
      exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, mul_ne_zero hc0 h.1, h.2.2⟩⟩]
    exact card_filter_comp (sympForm x.1) (fun a : F ↦ a ≠ 0 ∧ tr₂ a = s₁ ∧ tr₂ (c * a) = s₂) _
      (fun a _ ↦ card_filter_sympForm (by omega) x.2 a)
  have hind_eval : ∀ k' : Fin 5, (k' = 1 ∨ k' = 2 ∨ k' = 3) → (∀ c : F, c • x.1 ≠ y.1) →
      (Finset.univ.filter P).card = sympTraceIntersection (Fintype.card F) m
        (if s₁ = 0 then 1 else 2) (if s₂ = 0 then 1 else 2) k' := fun k' hk' hind ↦ by
    rw [show Finset.univ.filter P = Finset.univ.filter fun z : SympVec F m ↦
        (fun a ↦ a ≠ 0 ∧ tr₂ a = s₁) (sympForm x.1 z) ∧
          (fun b ↦ b ≠ 0 ∧ tr₂ b = s₂) (sympForm y.1 z) from rfl,
      card_filter_sympFormPair_prod hm x.2 hind (fun a ↦ a ≠ 0 ∧ tr₂ a = s₁)
        (fun b ↦ b ≠ 0 ∧ tr₂ b = s₂), card_filter_ne_zero_tr₂,
      card_filter_ne_zero_tr₂, hu, hq2,
      show (4 * u + 2) / 2 = 2 * u + 1 by omega, show (4 * u + 4) / 2 = 2 * u + 2 by omega]
    rcases zmod2_cases s₁ with rfl | rfl <;> rcases zmod2_cases s₂ with rfl | rfl <;>
      rcases hk' with rfl | rfl | rfl <;>
      simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, sympTraceIntersection, hq2] <;>
      (symm; exact Nat.div_eq_of_eq_mul_left (by positivity)
        (by (try rw [hb_eq]); (try rw [hc_eq2]); ring))
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · rw [sympTraceClass_eq_zero_iff] at hk; subst hk; rw [hcol 1 one_ne_zero (one_smul _ _)]
    rcases zmod2_cases s₁ with rfl | rfl <;> rcases zmod2_cases s₂ with rfl | rfl
    · simp only [one_mul, and_self, card_filter_ne_zero_tr₂, ↓reduceIte, hu, hq2,
        show (4 * u + 2) / 2 = 2 * u + 1 by omega, sympTraceIntersection]
      symm; exact Nat.div_eq_of_eq_mul_left (by positivity) (by ring)
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ h ↦ by
        rw [one_mul, h.2.1] at h; cases h.2.2), zero_mul]; rfl
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ h ↦ by
        rw [one_mul, h.2.1] at h; cases h.2.2), zero_mul]; rfl
    · simp only [one_mul, and_self, card_filter_ne_zero_tr₂, show (1 : ZMod 2) ≠ 0 by decide,
        ↓reduceIte, hu, show (4 * u + 4) / 2 = 2 * u + 2 by omega, sympTraceIntersection]
      symm; exact Nat.div_eq_of_eq_mul_left (by positivity) (by rw [hc_eq]; ring)
  · rw [sympTraceClass_eq_one_iff] at hk
    exact hind_eval 1 (Or.inl rfl) (fun c hc ↦ hk.1 (sympForm_eq_zero_of_smul ⟨c, hc⟩))
  · rw [sympTraceClass_eq_two_iff] at hk
    exact hind_eval 2 (Or.inr (Or.inl rfl)) (fun c hc ↦ hk.1 (sympForm_eq_zero_of_smul ⟨c, hc⟩))
  · rw [sympTraceClass_eq_three_iff] at hk
    exact hind_eval 3 (Or.inr (Or.inr rfl)) (fun c hc ↦ hk.1 ⟨c, hc⟩)
  · obtain ⟨c, hc0, hc1, hc⟩ := collinear_coeff_ne hk
    rw [hcol c hc0 hc, card_filter_ne_zero_tr₂_pair hc0 hc1, hu,
      show (4 * u + 4) / 4 = u + 1 by omega]
    rcases zmod2_cases s₁ with rfl | rfl <;> rcases zmod2_cases s₂ with rfl | rfl
    · simp only [and_self, ↓reduceIte, show u + 1 - 1 = u by omega, sympTraceIntersection, hq4]
      symm; exact Nat.div_eq_of_eq_mul_left (by positivity) (by ring)
    all_goals {
      dsimp only [sympTraceIntersection]
      simp only [show (1 : ZMod 2) ≠ 0 by decide, and_false, false_and, ↓reduceIte]
      symm
      exact Nat.div_eq_of_eq_mul_left (by positivity) (by rw [hc_eq]; ring) }

private lemma card_pair_one_two_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m)
    (x y : SympVertex F m) (s : ZMod 2) (k : Fin 5) (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = (if s = 0 then 1 else 2) ∧ sympTraceClass F m z y = 3).card =
      sympTraceIntersection (Fintype.card F) m (if s = 0 then 1 else 2) 3 k := by
  classical
  obtain ⟨u, hu⟩ := four_dvd_succ F hF
  have hq2 : 4 * u + 4 - 2 = 4 * u + 2 := by omega
  have hb_eq : (4 * u + 4) ^ (2 * m - 1) = (4 * u + 4) ^ (2 * m - 2) * (4 * u + 4) := by
    rw [← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  let Q : SympVec F m → Prop := fun z ↦
    z ≠ 0 ∧ sympTracePred x.1 z (if s = 0 then 1 else 2) ∧ sympTracePred z y.1 3
  let A := Finset.univ.filter fun z : SympVec F m ↦
    (sympForm x.1 z ≠ 0 ∧ tr₂ (sympForm x.1 z) = s) ∧ sympForm y.1 z = 0
  rw [card_pair_eq_vec]
  change (Finset.univ.filter Q).card = _
  have hcol0 : ∀ c : F, c ≠ 0 → c • x.1 = y.1 → (Finset.univ.filter Q).card = 0 :=
    fun c hc0 hc ↦ Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ h ↦ by
      have h1 := ((sympTracePred_one_two s x.1 z).mp h.2.1).1
      have h2 : sympForm z y.1 = 0 := h.2.2.2
      rw [← hc, sympForm_smul_right, sympForm_symm z x.1] at h2
      exact h1 ((mul_eq_zero.mp h2).resolve_left hc0))
  have hA : (∀ c : F, c • x.1 ≠ y.1) → A.card =
      (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s).card * Fintype.card F ^ (2 * m - 2) :=
    fun hind ↦ by
      have h01 : (Finset.univ.filter fun b : F ↦ b = 0).card = 1 := by
        rw [Finset.filter_eq' Finset.univ (0 : F)]; simp
      rw [show A = Finset.univ.filter fun z : SympVec F m ↦
          (sympForm x.1 z ≠ 0 ∧ tr₂ (sympForm x.1 z) = s) ∧ sympForm y.1 z = 0 from rfl,
        card_filter_sympFormPair_prod hm x.2 hind (fun a ↦ a ≠ 0 ∧ tr₂ a = s) (· = 0), h01,
        mul_one]
  have h12 : ∀ k' : Fin 5, (k' = 1 ∨ k' = 2) → sympForm x.1 y.1 ≠ 0 →
      (Finset.univ.filter Q).card =
        sympTraceIntersection (Fintype.card F) m (if s = 0 then 1 else 2) 3 k' := by
    intro k' hk' hα
    have hind : ∀ c : F, c • x.1 ≠ y.1 := fun c hc ↦ hα (sympForm_eq_zero_of_smul ⟨c, hc⟩)
    let B := Finset.univ.filter fun z : SympVec F m ↦
      (sympForm x.1 z ≠ 0 ∧ tr₂ (sympForm x.1 z) = s) ∧ ∃ c : F, c • z = y.1
    have hBsub : B ⊆ A := fun z hz ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨c, hc⟩ := hz.2
      exact ⟨hz.1, by rw [← hc, sympForm_smul_left, sympForm_self, mul_zero]⟩
    have heq : Finset.univ.filter Q = A \ B := by
      ext z; simp only [Q, A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [sympTracePred_one_two]; dsimp only [sympTracePred]; rw [sympForm_symm z y.1]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨h1, h2.2⟩, fun hB ↦ h2.1 hB.2⟩,
        fun ⟨⟨h1, h3⟩, hB⟩ ↦ ⟨fun h0 ↦ h1.1 (by rw [h0, sympForm_zero_right]), h1,
          fun hc ↦ hB ⟨h1, hc⟩, h3⟩⟩
    have hBcard : B.card = (Finset.univ.filter fun a : F ↦ a ≠ 0 ∧ tr₂ a = s).card := by
      refine (Finset.card_bij (fun a _ ↦ (a * (sympForm x.1 y.1)⁻¹) • y.1) ?_ ?_ ?_).symm
      · intro a ha; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have hf : sympForm x.1 ((a * (sympForm x.1 y.1)⁻¹) • y.1) = a := by
          rw [sympForm_smul_right, mul_assoc, inv_mul_cancel₀ hα, mul_one]
        exact ⟨by rw [hf]; exact ha, a⁻¹ * sympForm x.1 y.1, by
          rw [smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ ha.1, mul_inv_cancel₀ hα, one_mul,
            one_smul]⟩
      · intro a₁ _ a₂ _ h; have := congr_arg (sympForm x.1) h
        rwa [sympForm_smul_right, sympForm_smul_right, mul_assoc, mul_assoc, inv_mul_cancel₀ hα,
          mul_one, mul_one] at this
      · intro z hz; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        obtain ⟨c, hc⟩ := hz.2; have hc0 : c ≠ 0 := fun h0 ↦ y.2 (by rw [← hc, h0, zero_smul])
        refine ⟨sympForm x.1 z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, ?_⟩
        rw [show sympForm x.1 z * (sympForm x.1 y.1)⁻¹ = c⁻¹ by
          rw [← hc, sympForm_smul_right, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hz.1.1, one_mul],
          ← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [heq, Finset.card_sdiff_of_subset hBsub, hA hind, hBcard, card_filter_ne_zero_tr₂, hu,
      hq2, show (4 * u + 2) / 2 = 2 * u + 1 by omega, show (4 * u + 4) / 2 = 2 * u + 2 by omega]
    rcases zmod2_cases s with rfl | rfl <;> rcases hk' with rfl | rfl <;>
      dsimp only [sympTraceIntersection] <;>
      simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, hq2] <;>
      (rw [← Nat.mul_sub_one]; symm; exact Nat.div_eq_of_eq_mul_left (by positivity) (by ring))
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · rw [sympTraceClass_eq_zero_iff] at hk; subst hk; rw [hcol0 1 one_ne_zero (one_smul _ _)]
    rcases zmod2_cases s with rfl | rfl <;> rfl
  · rw [sympTraceClass_eq_one_iff] at hk; exact h12 1 (Or.inl rfl) hk.1
  · rw [sympTraceClass_eq_two_iff] at hk; exact h12 2 (Or.inr rfl) hk.1
  · rw [sympTraceClass_eq_three_iff] at hk
    rw [show Finset.univ.filter Q = A by
      ext z; simp only [Q, A, Finset.mem_filter, Finset.mem_univ, true_and, sympTracePred_one_two]
      dsimp only [sympTracePred]; rw [sympForm_symm z y.1]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h3⟩ ↦
        ⟨fun h0 ↦ h1.1 (by rw [h0, sympForm_zero_right]), h1, fun ⟨c, hc⟩ ↦ ?_, h3⟩⟩
      have hc0 : c ≠ 0 := fun h0 ↦ y.2 (by rw [← hc, h0, zero_smul])
      exact h1.1 ((mul_eq_zero.mp (by rw [← sympForm_smul_right, hc, hk.2] :
        c * sympForm x.1 z = 0)).resolve_left hc0),
      hA (fun c hc ↦ hk.1 ⟨c, hc⟩), card_filter_ne_zero_tr₂, hu, hq2,
      show (4 * u + 2) / 2 = 2 * u + 1 by omega, show (4 * u + 4) / 2 = 2 * u + 2 by omega]
    rcases zmod2_cases s with rfl | rfl <;> dsimp only [sympTraceIntersection] <;>
      simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, hq2] <;>
      (symm; exact Nat.div_eq_of_eq_mul_left (by positivity) (by (try rw [hb_eq]); ring))
  · obtain ⟨c, hc0, _, hc⟩ := collinear_coeff_ne hk; rw [hcol0 c hc0 hc]
    rcases zmod2_cases s with rfl | rfl <;> rfl

private lemma card_pair_three_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m)
    (x y : SympVertex F m) (k : Fin 5) (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = 3 ∧ sympTraceClass F m z y = 3).card =
      sympTraceIntersection (Fintype.card F) m 3 3 k := by
  classical
  let q := Fintype.card F
  let Lx : Finset (SympVec F m) := Finset.univ.image fun c : F ↦ c • x.1
  let Ly : Finset (SympVec F m) := Finset.univ.image fun c : F ↦ c • y.1
  have hLx : Lx.card = q :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ smul_left_injective F x.2 h)
  have hLy : Ly.card = q :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ smul_left_injective F y.2 h)
  let Q : SympVec F m → Prop := fun z ↦ z ≠ 0 ∧ sympTracePred x.1 z 3 ∧ sympTracePred z y.1 3
  rw [card_pair_eq_vec]; change (Finset.univ.filter Q).card = _
  have hcol : ∀ c : F, c ≠ 0 → c • x.1 = y.1 →
      (Finset.univ.filter Q).card = q * (q ^ (2 * m - 2) - 1) := fun c hc0 hc ↦ by
    let A := Finset.univ.filter fun z : SympVec F m ↦ sympForm x.1 z = 0
    have hLsub : Lx ⊆ A := fun z hz ↦ by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [sympForm_smul_right, sympForm_self, mul_zero]⟩
    rw [show Finset.univ.filter Q = A \ Lx by
      ext z; simp only [Q, A, Lx, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_image, true_and]; dsimp only [sympTracePred]
      rw [sympForm_symm z y.1, ← hc, sympForm_smul_left]
      refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨(mul_eq_zero.mp h2.2).resolve_left hc0, h1.1⟩,
        fun ⟨hzA, hzL⟩ ↦ ⟨fun h0 ↦ hzL ⟨0, by rw [h0, zero_smul]⟩, ⟨hzL, hzA⟩,
          ⟨fun ⟨d, hd⟩ ↦ hzL ⟨c * d⁻¹, by
            have hd0 : d ≠ 0 := fun h0 ↦ y.2 (by rw [← hc, ← hd, h0, zero_smul])
            rw [mul_smul, smul_comm, ← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩,
          by rw [hzA, mul_zero]⟩⟩⟩, Finset.card_sdiff_of_subset hLsub, hLx]
    change (Finset.univ.filter fun z : SympVec F m ↦ sympForm x.1 z = 0).card - q =
      q * (q ^ (2 * m - 2) - 1)
    rw [card_filter_sympForm (by omega) x.2 0, show q ^ (2 * m - 1) = q * q ^ (2 * m - 2) by
      rw [show 2 * m - 1 = 1 + (2 * m - 2) by omega, pow_add, pow_one],
      Nat.mul_sub_left_distrib, mul_one]
  have h12 : sympForm x.1 y.1 ≠ 0 → (Finset.univ.filter Q).card = q ^ (2 * m - 2) - 1 := fun hα ↦ by
    have hind : ∀ c : F, c • x.1 ≠ y.1 := fun c hc ↦ hα (sympForm_eq_zero_of_smul ⟨c, hc⟩)
    let S₀ := Finset.univ.filter fun z : SympVec F m ↦ sympForm x.1 z = 0 ∧ sympForm y.1 z = 0
    have h0 : (0 : SympVec F m) ∈ S₀ := by simp [S₀]
    rw [show Finset.univ.filter Q = S₀.erase 0 by
      ext z; simp only [Q, S₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
      dsimp only [sympTracePred]; rw [sympForm_symm z y.1]
      refine ⟨fun ⟨hz0, h1, h2⟩ ↦ ⟨hz0, h1.2, h2.2⟩,
        fun ⟨hz0, hfx, hfy⟩ ↦ ⟨hz0, ⟨fun ⟨c, hc⟩ ↦ ?_, hfx⟩, ⟨fun ⟨c, hc⟩ ↦ ?_, hfy⟩⟩⟩
      · have hc0 : c ≠ 0 := fun h0 ↦ hz0 (by rw [← hc, h0, zero_smul])
        exact hα ((mul_eq_zero.mp
          (by rw [sympForm_symm, ← sympForm_smul_right, hc, hfy])).resolve_left hc0)
      · exact hα (by rw [← hc, sympForm_smul_right, hfx, mul_zero]),
      Finset.card_erase_of_mem h0, card_filter_sympFormPair hm x.2 hind 0 0]
  rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl
  · rw [sympTraceClass_eq_zero_iff] at hk; subst hk; exact hcol 1 one_ne_zero (one_smul _ _)
  · rw [sympTraceClass_eq_one_iff] at hk; exact h12 hk.1
  · rw [sympTraceClass_eq_two_iff] at hk; exact h12 hk.1
  · rw [sympTraceClass_eq_three_iff] at hk
    have hind : ∀ c : F, c • x.1 ≠ y.1 := fun c hc ↦ hk.1 ⟨c, hc⟩
    let S₀ := Finset.univ.filter fun z : SympVec F m ↦ sympForm x.1 z = 0 ∧ sympForm y.1 z = 0
    have hsub : Lx ∪ Ly ⊆ S₀ := Finset.union_subset
      (fun z hz ↦ by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
                     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                       by rw [sympForm_smul_right, sympForm_self, mul_zero],
                       by rw [sympForm_smul_right, sympForm_symm, hk.2, mul_zero]⟩)
      (fun z hz ↦ by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
                     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                       by rw [sympForm_smul_right, hk.2, mul_zero],
                       by rw [sympForm_smul_right, sympForm_self, mul_zero]⟩)
    have hinter : Lx ∩ Ly = {0} := by
      ext z; simp only [Lx, Ly, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ?_, fun hz ↦ ⟨⟨0, by rw [hz, zero_smul]⟩,
        ⟨0, by rw [hz, zero_smul]⟩⟩⟩
      by_cases hc₂0 : c₂ = 0
      · rw [← hc₂, hc₂0, zero_smul]
      · exact (hind (c₂⁻¹ * c₁) (by
          rw [mul_smul, hc₁, ← hc₂, smul_smul, inv_mul_cancel₀ hc₂0, one_smul])).elim
    have hunion : (Lx ∪ Ly).card = 2 * q - 1 := by
      have := Finset.card_union_add_card_inter Lx Ly
      rw [hLx, hLy, hinter, Finset.card_singleton] at this; omega
    have ha_ge : 2 * q ≤ q ^ (2 * m - 2) := by
      have h1 : q ^ 2 ≤ q ^ (2 * m - 2) := Nat.pow_le_pow_right (by omega) (by omega); nlinarith
    rw [show Finset.univ.filter Q = S₀ \ (Lx ∪ Ly) by
      ext z; simp only [Q, S₀, Lx, Ly, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, Finset.mem_image, true_and, not_or]; dsimp only [sympTracePred]
      rw [sympForm_symm z y.1]
      refine ⟨fun ⟨hz0, h1, h2⟩ ↦ ⟨⟨h1.2, h2.2⟩, fun ⟨c, hc⟩ ↦ h1.1 ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩,
        fun ⟨⟨hfx, hfy⟩, hxL, hyL⟩ ↦ ⟨fun h0 ↦ hxL ⟨0, by rw [h0, zero_smul]⟩,
          ⟨fun ⟨c, hc⟩ ↦ hxL ⟨c, hc⟩, hfx⟩, ⟨fun ⟨c, hc⟩ ↦ ?_, hfy⟩⟩⟩
      · have hc0 : c ≠ 0 := fun h0 ↦ hz0 (by rw [← hc, h0, zero_smul])
        exact h2.1 ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
      · have hc0 : c ≠ 0 := fun h0 ↦ y.2 (by rw [← hc, h0, zero_smul])
        exact hyL ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩,
      Finset.card_sdiff_of_subset hsub, card_filter_sympFormPair hm x.2 hind 0 0, hunion]
    change q ^ (2 * m - 2) - (2 * q - 1) = q ^ (2 * m - 2) - 2 * q + 1; omega
  · obtain ⟨c, hc0, _, hc⟩ := collinear_coeff_ne hk; exact hcol c hc0 hc

private lemma card_pair_symm {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {m : ℕ} (x y : SympVertex F m) (i j : Fin 5) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = i ∧ sympTraceClass F m z y = j).card =
      (Finset.univ.filter fun z : SympVertex F m ↦
        sympTraceClass F m y z = j ∧ sympTraceClass F m z x = i).card := by
  congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [sympTraceClass_symm x z, sympTraceClass_symm z y, and_comm]

private lemma card_sympTraceClass_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] {m : ℕ} (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) (i j k : Fin 5)
    {x y : SympVertex F m} (hk : sympTraceClass F m x y = k) :
    (Finset.univ.filter fun z : SympVertex F m ↦
      sympTraceClass F m x z = i ∧ sympTraceClass F m z y = j).card =
      sympTraceIntersection (Fintype.card F) m i j k := by
  have hsym := sympTraceClass_symm x y ▸ hk
  by_cases hi0 : i = 0; · subst hi0; exact card_pair_zero_left x y j k hk
  by_cases hj0 : j = 0
  · subst hj0; rw [card_pair_symm, card_pair_zero_left y x i k hsym, sympTraceIntersection_comm]
  by_cases hi4 : i = 4; · subst hi4; exact card_pair_four_left hF x y hj0 hk
  by_cases hj4 : j = 4
  · subst hj4
    rw [card_pair_symm, card_pair_four_left hF y x hi0 hsym, sympTraceIntersection_comm]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hi0
  all_goals try exact absurd rfl hi4
  all_goals rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hj0
  all_goals try exact absurd rfl hj4
  · exact card_pair_one_two hF hm x y 0 0 k hk
  · exact card_pair_one_two hF hm x y 0 1 k hk
  · exact card_pair_one_two_three hF hm x y 0 k hk
  · exact card_pair_one_two hF hm x y 1 0 k hk
  · exact card_pair_one_two hF hm x y 1 1 k hk
  · exact card_pair_one_two_three hF hm x y 1 k hk
  · rw [card_pair_symm]; simpa using
      (card_pair_one_two_three hF hm y x 0 k hsym).trans (sympTraceIntersection_comm _ m 1 3 k)
  · rw [card_pair_symm]; simpa using
      (card_pair_one_two_three hF hm y x 1 k hsym).trans (sympTraceIntersection_comm _ m 2 3 k)
  · exact card_pair_three_three hF hm x y k hk

/-- The symplectic-trace matrices `sympTraceAdj F m` form a 4-class symmetric association
scheme on `SympVertex F m` for any finite field $F$ of characteristic $2$ with $q \ge 4$
and any $m \ge 2$. -/
theorem sympTraceAdj_isSymmAssociationScheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) :
    IsSymmAssociationScheme (0 : Fin 5) (sympTraceAdj F m) := by
  rw [sympTraceAdj_def, isSymmAssociationScheme_relAdjMatrix_iff, isSymmRelAssociationScheme_iff,
    isRelAssociationScheme_iff]
  refine ⟨⟨fun i ↦ sympTraceClass_nonempty hF hm i,
    fun x y ↦ ⟨sympTraceClass F m x y, rfl, fun _ h ↦ h.symm⟩,
    Set.ext fun ⟨x, y⟩ ↦ sympTraceClass_eq_zero_iff x y,
    fun i ↦ ⟨i, Set.ext fun ⟨x, y⟩ ↦ by simp [sympTraceClass_symm x y]⟩,
    fun i j k ↦ ⟨sympTraceIntersection (Fintype.card F) m i j k, fun x y hxy ↦ by
      rw [← card_sympTraceClass_pair hF hm i j k hxy]; congr 1; ext z; simp⟩⟩,
    fun i ↦ Set.ext fun ⟨x, y⟩ ↦ by simp [sympTraceClass_symm x y]⟩

/-- Every intersection number $p_{i,j}^k$ of `sympTraceAdj F m` equals the closed-form table
`sympTraceIntersection (Fintype.card F) m i j k` (matching $B_0, \dots, B_4$ with
$p_{1,4}^1 = (q-4)/2$ and $p_{1,4}^2 = (q-2)/2$). -/
theorem sympTraceAdj_intersectionNumber (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) (i j k : Fin 5) :
    intersectionNumber (sympTraceAdj F m) i j k =
      sympTraceIntersection (Fintype.card F) m i j k := by
  have hS := (sympTraceAdj_isSymmAssociationScheme F m hF hm).isAssociationScheme
  obtain ⟨⟨x, y⟩, hxy⟩ := sympTraceClass_nonempty hF hm k
  have hk : sympTraceAdj F m k x y = 1 := (sympTraceAdj_apply_eq_one_iff F m k x y).mpr hxy
  rw [← hS.card_filter_eq_intersectionNumber hk]
  convert card_sympTraceClass_pair hF hm i j k hxy using 2; ext z; simp

/-- Every valency $k_i$ of `sympTraceAdj F m` equals `sympTraceValency (Fintype.card F) m i`. -/
theorem sympTraceAdj_valency (F : Type*) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (m : ℕ) (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) (i : Fin 5) :
    valency (sympTraceAdj F m) i = sympTraceValency (Fintype.card F) m i := by
  have hsym := sympTraceAdj_isSymmAssociationScheme F m hF hm
  rw [hsym.isAssociationScheme.valency_eq_intersectionNumber,
    hsym.isAssociationScheme.transposeIndex_eq_self_of_isSymm (hsym.isSymm i),
    sympTraceAdj_intersectionNumber F m hF hm i i 0]
  fin_cases i <;> rfl

end ValencyAndIntersection

/-! ### Section 4: First Eigenmatrix Certification -/

section FirstEigenmatrix

/-- First eigenmatrix $P \in \mathrm{Mat}_{5 \times 5}(\mathbb{C})$ of the 4-class
symplectic-trace scheme, with $P_{2,3} = +(q - 1)(q^{m - 1} - 1)$. -/
noncomputable def sympTraceEigenmatrix (q m : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
  Matrix.of ![
    ![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2, qc * (qc ^ (2 * m - 2) - 1), qc - 2],
    ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
    ![1, -(qc - 2) * r / 2, -qm / 2, (qc - 1) * (r - 1), qc - 2],
    ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]
  ]

/-- Definitional unfolding of `sympTraceEigenmatrix`. -/
theorem sympTraceEigenmatrix_def (q m : ℕ) :
    sympTraceEigenmatrix q m =
      let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
      Matrix.of ![
        ![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2,
          qc * (qc ^ (2 * m - 2) - 1), qc - 2],
        ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
        ![1, -(qc - 2) * r / 2, -qm / 2, (qc - 1) * (r - 1), qc - 2],
        ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]
      ] := by rfl

/-- Entrywise evaluation of `sympTraceEigenmatrix`. -/
@[simp, grind =] theorem sympTraceEigenmatrix_apply (q m : ℕ) (k i : Fin 5) :
    sympTraceEigenmatrix q m k i =
      (let qc : ℂ := q; let r : ℂ := qc ^ (m - 1); let qm : ℂ := qc ^ m
      ![![1, (qc - 2) * qc ^ (2 * m - 1) / 2, qc ^ (2 * m) / 2,
          qc * (qc ^ (2 * m - 2) - 1), qc - 2],
        ![1, (qc - 2) * r / 2, qm / 2, -(qc - 1) * (r + 1), qc - 2],
        ![1, -(qc - 2) * r / 2, -qm / 2, (qc - 1) * (r - 1), qc - 2],
        ![1, qm / 2, -qm / 2, 0, -1], ![1, -qm / 2, qm / 2, 0, -1]] k i) := by rfl

private lemma cast_div2 {n : ℕ} (h : 2 ∣ n) : ((n / 2 : ℕ) : ℂ) = (n : ℂ) / 2 := by
  rw [Nat.cast_div h (by norm_num)]; norm_num

private lemma cast_div4 {n : ℕ} (h : 4 ∣ n) : ((n / 4 : ℕ) : ℂ) = (n : ℂ) / 4 := by
  rw [Nat.cast_div h (by norm_num)]; norm_num

private lemma sympTraceEigenmatrix_mul {q m : ℕ} (hq : 4 ∣ q) (hq4 : 4 ≤ q) (hm : 2 ≤ m)
    (i k s : Fin 5) :
    ∑ r : Fin 5, sympTraceEigenmatrix q m k r * (sympTraceIntersection q m i s r : ℂ) =
      sympTraceEigenmatrix q m k i * sympTraceEigenmatrix q m k s := by
  obtain ⟨t, ht⟩ := hq; let r : ℂ := (q : ℂ) ^ (m - 1)
  have ha_eq : q ^ (2 * m - 2) = (q ^ (m - 1)) ^ 2 := by
    rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  have hb_eq : q ^ (2 * m - 1) = q * (q ^ (m - 1)) ^ 2 := by
    rw [← ha_eq, ← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hc_eq : q ^ (2 * m) = q ^ 2 * (q ^ (m - 1)) ^ 2 := by
    rw [← ha_eq, ← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have hr2m2 : (q : ℂ) ^ (2 * m - 2) = r ^ 2 := by
    dsimp [r]; rw [← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]
  have hr2m1 : (q : ℂ) ^ (2 * m - 1) = (q : ℂ) * r ^ 2 := by
    rw [← hr2m2, ← pow_succ', show 2 * m - 2 + 1 = 2 * m - 1 by omega]
  have hr2m : (q : ℂ) ^ (2 * m) = (q : ℂ) ^ 2 * r ^ 2 := by
    rw [← hr2m2, ← pow_add, show 2 + (2 * m - 2) = 2 * m by omega]
  have hrm : (q : ℂ) ^ m = (q : ℂ) * r := by
    dsimp [r]; rw [← pow_succ', show m - 1 + 1 = m by omega]
  have ha1 : 1 ≤ q ^ (2 * m - 2) := Nat.one_le_pow _ _ (by omega)
  have ha2q : 2 * q ≤ q ^ (2 * m - 2) := by
    have := Nat.pow_le_pow_right (show 1 ≤ q by omega) (show 2 ≤ 2 * m - 2 by omega); nlinarith
  have h2q : 2 ∣ q := ⟨2 * t, by omega⟩; have h2qm2 : 2 ∣ q - 2 := ⟨2 * t - 1, by omega⟩
  have h4qm4 : 4 ∣ q - 4 := ⟨t - 1, by omega⟩
  have h4sq : 4 ∣ (q - 2) ^ 2 :=
    ⟨(2 * t - 1) ^ 2, by rw [show q - 2 = 2 * (2 * t - 1) by omega]; ring⟩
  have h2b : 2 ∣ q ^ (2 * m - 1) := hb_eq ▸ dvd_mul_of_dvd_left h2q _
  have h2c : 2 ∣ q ^ (2 * m) := hc_eq ▸ dvd_mul_of_dvd_left (dvd_pow h2q (by decide)) _
  have h4c : 4 ∣ q ^ (2 * m) := hc_eq ▸ dvd_mul_of_dvd_left (dvd_pow ⟨t, ht⟩ (by decide)) _
  have ca : ((q ^ (2 * m - 2) : ℕ) : ℂ) = r ^ 2 := by rw [ha_eq]; push_cast; rfl
  have cb : ((q ^ (2 * m - 1) : ℕ) : ℂ) = q * r ^ 2 := by rw [hb_eq]; push_cast; rfl
  have cc : ((q ^ (2 * m) : ℕ) : ℂ) = (q : ℂ) ^ 2 * r ^ 2 := by rw [hc_eq]; push_cast; rfl
  have cs2 : ((q - 2 : ℕ) : ℂ) = q - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cs3 : ((q - 3 : ℕ) : ℂ) = q - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cs4 : ((q - 4 : ℕ) : ℂ) = q - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have csa1 : ((q ^ (2 * m - 2) - 1 : ℕ) : ℂ) = r ^ 2 - 1 := by
    rw [Nat.cast_sub ha1, ca]; norm_num
  have csa2q : ((q ^ (2 * m - 2) - 2 * q + 1 : ℕ) : ℂ) = r ^ 2 - 2 * q + 1 := by
    rw [Nat.cast_add, Nat.cast_sub ha2q, ca]; push_cast; rfl
  have cf1 : (((q - 2) * q ^ (2 * m - 1) / 2 : ℕ) : ℂ) = (q - 2) * (q * r ^ 2) / 2 := by
    rw [cast_div2 (dvd_mul_of_dvd_left h2qm2 _), Nat.cast_mul, cs2, cb]
  have cf2 : (((q - 2) ^ 2 * q ^ (2 * m - 2) / 4 : ℕ) : ℂ) = (q - 2) ^ 2 * r ^ 2 / 4 := by
    rw [cast_div4 (h4sq.mul_right _), Nat.cast_mul, Nat.cast_pow, cs2, ca]
  have cf3 : (((q - 4) * q ^ (2 * m - 1) / 4 : ℕ) : ℂ) = (q - 4) * (q * r ^ 2) / 4 := by
    rw [cast_div4 (dvd_mul_of_dvd_left h4qm4 _), Nat.cast_mul, cs4, cb]
  have cf4 : (((q - 2) * q ^ (2 * m - 1) / 4 : ℕ) : ℂ) = (q - 2) * (q * r ^ 2) / 4 := by
    rw [cast_div4 (by simpa [show 2 * 2 = 4 by rfl] using mul_dvd_mul h2qm2 h2b),
      Nat.cast_mul, cs2, cb]
  have cf5 : ((q ^ (2 * m) / 4 : ℕ) : ℂ) = (q : ℂ) ^ 2 * r ^ 2 / 4 := by rw [cast_div4 h4c, cc]
  have cf6 : (((q - 2) * (q ^ (2 * m - 2) - 1) / 2 : ℕ) : ℂ) = (q - 2) * (r ^ 2 - 1) / 2 := by
    rw [cast_div2 (dvd_mul_of_dvd_left h2qm2 _), Nat.cast_mul, cs2, csa1]
  have cf7 : (((q - 2) * q ^ (2 * m - 2) / 2 : ℕ) : ℂ) = (q - 2) * r ^ 2 / 2 := by
    rw [cast_div2 (dvd_mul_of_dvd_left h2qm2 _), Nat.cast_mul, cs2, ca]
  have cf8 : (((q - 4) / 2 : ℕ) : ℂ) = (q - 4) / 2 := by
    rw [cast_div2 (dvd_trans ⟨2, rfl⟩ h4qm4), cs4]
  have cf9 : (((q - 2) / 2 : ℕ) : ℂ) = (q - 2) / 2 := by rw [cast_div2 h2qm2, cs2]
  have cf10 : ((q ^ (2 * m) / 2 : ℕ) : ℂ) = (q : ℂ) ^ 2 * r ^ 2 / 2 := by rw [cast_div2 h2c, cc]
  have cf11 : ((q * (q ^ (2 * m - 2) - 1) / 2 : ℕ) : ℂ) = q * (r ^ 2 - 1) / 2 := by
    rw [cast_div2 (dvd_mul_of_dvd_left h2q _), Nat.cast_mul, csa1]
  have cf12 : ((q ^ (2 * m - 1) / 2 : ℕ) : ℂ) = q * r ^ 2 / 2 := by rw [cast_div2 h2b, cb]
  have cf13 : ((q / 2 : ℕ) : ℂ) = q / 2 := cast_div2 h2q
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases s with rfl | rfl | rfl | rfl | rfl <;> simp [sympTraceIntersection]
  all_goals (rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases s with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_five, sympTraceEigenmatrix_apply, sympTraceIntersection, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_mul, hr2m2, hr2m1,
      hr2m, hrm, cs2, cs3, csa1, csa2q, cf1, cf2, cf3, cf4, cf5, cf6, cf7, cf8, cf9, cf10, cf11,
      cf12, cf13, Nat.cast_zero, Nat.cast_one] <;> ring)

/-- Existence of a primitive idempotent basis $(E_0, \dots, E_4)$ realizing the repaired first
eigenmatrix `sympTraceEigenmatrix (Fintype.card F) m` ($P_{2,3} = +(q - 1)(q^{m - 1} - 1)$). -/
theorem sympTraceAdj_exists_firstEigenmatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (hF : 4 ≤ Fintype.card F) (hm : 2 ≤ m) :
    ∃ E : Fin 5 → Matrix (SympVertex F m) (SympVertex F m) ℂ,
      ((sympTraceAdj_isSymmAssociationScheme F m hF hm).isAssociationScheme
        ).IsPrimitiveIdempotentBasis 0 E ∧
        firstEigenmatrix (sympTraceAdj F m) E = sympTraceEigenmatrix (Fintype.card F) m := by
  have hsym := sympTraceAdj_isSymmAssociationScheme F m hF hm
  have hq4 := four_dvd_card F hF; let q := Fintype.card F
  have hrow : Function.Injective fun k i : Fin 5 ↦ sympTraceEigenmatrix q m k i := by
    intro k₁ k₂ h
    have h2 : (sympTraceEigenmatrix q m k₁ 2).re = (sympTraceEigenmatrix q m k₂ 2).re :=
      congr_arg Complex.re (congr_fun h 2)
    have h4 : (sympTraceEigenmatrix q m k₁ 4).re = (sympTraceEigenmatrix q m k₂ 4).re :=
      congr_arg Complex.re (congr_fun h 4)
    have hqr : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hF
    have hpow_lt : (q : ℝ) ^ m < (q : ℝ) ^ (2 * m) := pow_lt_pow_right₀ (by linarith) (by omega)
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by linarith) m
    have hpow_re : ∀ n : ℕ, ((q : ℂ) ^ n).re = (q : ℝ) ^ n := fun n ↦ by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
    rcases fin5_cases k₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases fin5_cases k₂ with rfl | rfl | rfl | rfl | rfl <;> try rfl
    all_goals
      simp only [sympTraceEigenmatrix_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.div_ofNat_re, Complex.natCast_re,
        Complex.neg_re, Complex.sub_re, Complex.re_ofNat, Complex.one_re, hpow_re] at h2 h4
      linarith
  refine hsym.isCommAssociationScheme.exists_primitiveIdempotentBasis_of_mul_intersectionMatrix
    rfl 0 (sympTraceEigenmatrix q m) hrow
    (fun k ↦ by rcases fin5_cases k with rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [sympTraceAdj_valency F m hF hm i]
    obtain ⟨t, ht⟩ := hq4; have ha1 : 1 ≤ q ^ (2 * m - 2) := Nat.one_le_pow _ _ (by omega)
    have h2q : 2 ∣ q := ⟨2 * t, by omega⟩; have h2qm2 : 2 ∣ q - 2 := ⟨2 * t - 1, by omega⟩
    rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simp [sympTraceEigenmatrix_apply, sympTraceValency_apply]
    · simp only [sympTraceEigenmatrix_apply, sympTraceValency_apply, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [cast_div2 (dvd_mul_of_dvd_left h2qm2 _), Nat.cast_mul, Nat.cast_sub (by omega)]
      dsimp only [q]; norm_num
    · simp only [sympTraceEigenmatrix_apply, sympTraceValency_apply, Fin.isValue, Matrix.cons_val]
      rw [cast_div2 (by rw [show 2 * m = 1 + (2 * m - 1) by omega, pow_add, pow_one]
                        exact dvd_mul_of_dvd_left h2q _)]; dsimp only [q]; norm_num
    · simp only [sympTraceEigenmatrix_apply, sympTraceValency_apply, Fin.isValue, Matrix.cons_val]
      rw [Nat.cast_mul q, Nat.cast_sub ha1]; norm_num
    · simp only [sympTraceEigenmatrix_apply, sympTraceValency_apply, Fin.isValue, Matrix.cons_val]
      rw [Nat.cast_sub (by omega)]; dsimp only [q]; norm_num
  · ext k s; rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, intersectionMatrix_apply,
      sympTraceAdj_intersectionNumber F m hF hm]
    exact sympTraceEigenmatrix_mul hq4 hF hm i k s

end FirstEigenmatrix

/-! ### Section 5: Concrete $\mathrm{GF}(4)$, $m = 2$ Witness (`|X| = 255`) -/

section ConcreteWitness

/-- For $F = \mathrm{GF}(4)$ (`GaloisField 2 2`) and $m = 2$, $|V \setminus \{0\}| = 255$. -/
theorem card_sympVertex_f4_two (instF : Fintype (GaloisField 2 2))
    (instD : DecidableEq (GaloisField 2 2)) :
    @Fintype.card (SympVertex (GaloisField 2 2) 2) (Subtype.fintype _) = 255 := by
  let _ := instF; let _ := instD
  have h4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  rw [card_sympVertex, h4]; norm_num

/-- Concrete witness for $(q, m) = (4, 2)$ over `GaloisField 2 2` ($|X| = 255$):
`sympTraceAdj` forms a 4-class symmetric association scheme with first eigenmatrix
`sympTraceEigenmatrix 4 2`. -/
theorem sympTraceAdj_f4_two_witness (instF : Fintype (GaloisField 2 2))
    (instD : DecidableEq (GaloisField 2 2)) :
    let _ := instF; let _ := instD
    let A := sympTraceAdj (GaloisField 2 2) 2
    ∃ (h : IsSymmAssociationScheme (0 : Fin 5) A)
      (E : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
        (SympVertex (GaloisField 2 2) 2) ℂ),
      h.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E ∧
        firstEigenmatrix A E = sympTraceEigenmatrix 4 2 := by
  let _ := instF; let _ := instD
  have h4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hF : 4 ≤ Fintype.card (GaloisField 2 2) := by omega
  obtain ⟨E, hE, hP⟩ := sympTraceAdj_exists_firstEigenmatrix (GaloisField 2 2) 2 hF le_rfl
  exact ⟨sympTraceAdj_isSymmAssociationScheme (GaloisField 2 2) 2 hF le_rfl, E, hE, h4 ▸ hP⟩

/-- Unconditional existence of the $(q, m) = (4, 2)$ symplectic-trace scheme on `255`
vertices over `GaloisField 2 2`. -/
theorem exists_sympTraceAdj_f4_two :
    ∃ (_ : Fintype (SympVertex (GaloisField 2 2) 2))
      (_ : DecidableEq (SympVertex (GaloisField 2 2) 2)),
      Fintype.card (SympVertex (GaloisField 2 2) 2) = 255 ∧
        ∃ A : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
            (SympVertex (GaloisField 2 2) 2) ℂ,
          ∃ (h : IsSymmAssociationScheme (0 : Fin 5) A)
            (E : Fin 5 → Matrix (SympVertex (GaloisField 2 2) 2)
              (SympVertex (GaloisField 2 2) 2) ℂ),
            h.isAssociationScheme.IsPrimitiveIdempotentBasis 0 E ∧
              firstEigenmatrix A E = sympTraceEigenmatrix 4 2 := by
  let instF : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  classical
  obtain ⟨h, E, hE, hP⟩ := sympTraceAdj_f4_two_witness instF inferInstance
  exact ⟨inferInstance, inferInstance, card_sympVertex_f4_two instF inferInstance, _, h, E, hE,
    hP⟩

end ConcreteWitness

end Papers.arxiv_1612_00926
