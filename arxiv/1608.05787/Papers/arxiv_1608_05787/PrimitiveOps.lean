module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sewon Park, Franz Brauße, Pieter Collins,
   SunYoung Kim, Michal Konečný, Gyesik Lee, Norbert Müller, Eike Neumann, Norbert Preining,
   Martin Ziegler, "Semantics, Specification Logic, and Hoare Logic of Exact Real Computation",
   arXiv:1608.05787 (v10), https://arxiv.org/abs/1608.05787, DOI:
   https://doi.org/10.46298/lmcs-20(2:17)2024. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05787.Representations

import Mathlib.Computability.Reduce
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Computability of Primitive Operations (`Examples 2.1`)

Formalizes **Examples 2.1** (`exa:primitive1`) of `arXiv:1608.05787v10` (`lmcs_final.tex`):
Type-2 computability of identity, Kleene and integer constants, Kleene logic (`kneg`, `kland`,
`klor`), integer arithmetic and comparisons, real arithmetic (`+`, `*`, `-`, `⁻¹`), precision
embedding `ι(p) = 2^p`, Kleene-valued real comparison `⋖`, and homogeneous/heterogeneous
array projection and update.

## Main declarations

- **Examples 2.1**: `isComputablePartial_id`, `isComputablePartial_const_kleene`,
  `isComputablePartial_const_int`, `isComputablePartial_kneg`, `isComputablePartial_kland`,
  `isComputablePartial_klor`, `isComputablePartial_intAdd`, `isComputablePartial_intNeg`,
  `isComputablePartial_intEqK`, `isComputablePartial_intLeK`, `isComputablePartial_realAdd`,
  `isComputablePartial_realMul`, `isComputablePartial_realNeg`, `isComputablePartial_realInv`,
  `isComputablePartial_iota`, `isComputablePartial_ercLt`, `isComputablePartial_semproj`,
  `isComputablePartial_semupdate`, `isComputablePartial_semprojFin`,
  `isComputablePartial_semupdateFin`.
-/

@[expose] public section

open Computability Weihrauch
open scoped Topology

namespace Papers.arxiv_1608_05787

/-! ### 5. Examples 2.1: Computability of All Primitive Operations (`exa:primitive1`) -/

/-- **Examples 2.1(1)**: identity is computable on any represented space. -/
theorem isComputablePartial_id {X : Type*} (δ : Representation X) :
    IsComputablePartial δ δ (fun x ↦ .val x) :=
  isComputablePartial_of_isComputableMap_total (IsComputableMap.id δ)

/-- **Examples 2.1(2a)**: constant Kleene values are computable from any represented space. -/
theorem isComputablePartial_const_kleene {X : Type*} (δ : Representation X) (b : Kleene) :
    IsComputablePartial δ kleeneRep (fun _ ↦ .val b) := by
  have hb : kleeneRep.IsComputablePoint b := Representation.isComputablePoint_iff.mpr <| by
    cases b with
    | tt => exact ⟨fun _ ↦ encodeInt 1, Computable.const _,
        mem_kleeneRep_iff.mpr ⟨0, fun _ h ↦ by omega, fun _ _ ↦ by simp⟩⟩
    | ff => exact ⟨fun _ ↦ encodeInt (-1), Computable.const _,
        mem_kleeneRep_iff.mpr ⟨0, fun _ h ↦ by omega, fun _ _ ↦ by simp⟩⟩
    | uu => exact ⟨fun _ ↦ encodeInt 0, Computable.const _,
        mem_kleeneRep_iff.mpr fun _ ↦ by simp⟩
  exact isComputablePartial_of_isComputableMap_total (IsComputableMap.const δ hb)

/-- **Examples 2.1(2b)**: constant integers are computable from any represented space. -/
theorem isComputablePartial_const_int {X : Type*} (δ : Representation X) (k : ℤ) :
    IsComputablePartial δ intRep (fun _ ↦ .val k) := by
  have hk : intRep.IsComputablePoint k := Representation.isComputablePoint_iff.mpr
    ⟨fun _ ↦ encodeInt k, Computable.const _, mem_intRep_iff.mpr fun _ ↦ by simp⟩
  exact isComputablePartial_of_isComputableMap_total (IsComputableMap.const δ hk)

/-- **Examples 2.1(3a)**: Kleene negation `kneg` is computable. -/
theorem isComputablePartial_kneg :
    IsComputablePartial kleeneRep kleeneRep (fun b ↦ .val (Kleene.kneg b)) := by
  let f : ℕ → ℕ := fun c ↦ encodeInt (-(decodeInt c))
  have hf : Computable f :=
    computable_encodeInt.comp (primrec_int_neg.to_comp.comp computable_decodeInt)
  refine ⟨fun p ↦ Part.some fun n ↦ f (p n), isType2Computable_mapStream hf,
    fun p b y hbp hy ↦ ?_⟩
  cases hy
  have hfval : ∀ i, intStream (fun n ↦ f (p n)) i = -intStream p i := fun i ↦ by
    simp [f]
  refine ⟨fun n ↦ f (p n), Part.mem_some _, mem_kleeneRep_iff.mpr ?_⟩
  rw [mem_kleeneRep_iff] at hbp
  cases b with
  | tt =>
    obtain ⟨N, h0, h1⟩ := hbp
    exact ⟨N, fun i hi ↦ by rw [hfval, h0 i hi]; omega, fun i hi ↦ by rw [hfval, h1 i hi]⟩
  | ff =>
    obtain ⟨N, h0, h1⟩ := hbp
    exact ⟨N, fun i hi ↦ by rw [hfval, h0 i hi]; omega, fun i hi ↦ by rw [hfval, h1 i hi]; omega⟩
  | uu =>
    exact fun i ↦ by rw [hfval, hbp i]; omega

/-- **Examples 2.1(3b)**: Kleene conjunction `kland` is computable. -/
theorem isComputablePartial_kland :
    IsComputablePartial (kleeneRep.prod kleeneRep) kleeneRep
      (fun p ↦ .val (Kleene.kland p.1 p.2)) := by
  let combine : ℤ → ℤ → ℤ := fun a b ↦
    if a = -1 ∨ b = -1 then -1 else if a = 1 ∧ b = 1 then 1 else 0
  let f : ℕ → ℕ → ℕ := fun c₁ c₂ ↦
    encodeInt (combine (decodeInt c₁) (decodeInt c₂))
  have hf : Computable₂ f := by
    have h1 : Computable fun p : ℕ × ℕ ↦ decodeInt p.1 := computable_decodeInt.comp Computable.fst
    have h2 : Computable fun p : ℕ × ℕ ↦ decodeInt p.2 := computable_decodeInt.comp Computable.snd
    have hff1 : ComputablePred fun p : ℕ × ℕ ↦ decodeInt p.1 = -1 :=
      Computable.computablePred (Primrec.eq.decide.to_comp.comp h1 (Computable.const (-1 : ℤ)))
    have hff2 : ComputablePred fun p : ℕ × ℕ ↦ decodeInt p.2 = -1 :=
      Computable.computablePred (Primrec.eq.decide.to_comp.comp h2 (Computable.const (-1 : ℤ)))
    have htt1 : ComputablePred fun p : ℕ × ℕ ↦ decodeInt p.1 = 1 :=
      Computable.computablePred (Primrec.eq.decide.to_comp.comp h1 (Computable.const (1 : ℤ)))
    have htt2 : ComputablePred fun p : ℕ × ℕ ↦ decodeInt p.2 = 1 :=
      Computable.computablePred (Primrec.eq.decide.to_comp.comp h2 (Computable.const (1 : ℤ)))
    exact (computable_encodeInt.comp
      (computable_ite (computablePred_or hff1 hff2) (Computable.const (-1 : ℤ))
        (computable_ite (computablePred_and htt1 htt2) (Computable.const (1 : ℤ))
          (Computable.const (0 : ℤ))))).to₂
  refine ⟨fun p ↦ Part.some fun n ↦ f (fstStream p n) (sndStream p n),
    isType2Computable_zipPairStream hf, fun p xy z hxy hz ↦ ?_⟩
  cases hz
  rcases xy with ⟨b₁, b₂⟩
  obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq, mem_kleeneRep_iff] at h1
  rw [← sndStream_eq_oddSubseq, mem_kleeneRep_iff] at h2
  refine ⟨_, Part.mem_some _, mem_kleeneRep_iff.mpr ?_⟩
  have hval : ∀ i, intStream (fun n ↦ f (fstStream p n) (sndStream p n)) i =
      combine (intStream (fstStream p) i) (intStream (sndStream p) i) := fun i ↦ by
    simp [f]
  cases b₁ <;> cases b₂
  · obtain ⟨N₁, h10, h11⟩ := h1; obtain ⟨N₂, h20, h21⟩ := h2
    refine ⟨max N₁ N₂, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval]
      rcases lt_or_ge i N₁ with ha | ha
      · rcases lt_or_ge i N₂ with hb | hb
        · rw [h10 i ha, h20 i hb]; rfl
        · rw [h10 i ha, h21 i hb]; rfl
      · have hb : i < N₂ := by omega
        rw [h11 i ha, h20 i hb]; rfl
    · rw [hval, h11 i (le_trans (le_max_left _ _) hi), h21 i (le_trans (le_max_right _ _) hi)]
      rfl
  · obtain ⟨N₁, h10, h11⟩ := h1; obtain ⟨N₂, h20, h21⟩ := h2
    refine ⟨N₂, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval, h20 i hi]
      rcases lt_or_ge i N₁ with ha | ha
      · rw [h10 i ha]; rfl
      · rw [h11 i ha]; rfl
    · rw [hval, h21 i hi]; simp [combine]
  · obtain ⟨N₁, h10, h11⟩ := h1
    intro i; rw [hval, h2 i]
    rcases lt_or_ge i N₁ with ha | ha
    · rw [h10 i ha]; rfl
    · rw [h11 i ha]; rfl
  · obtain ⟨N₁, h10, h11⟩ := h1; obtain ⟨N₂, h20, h21⟩ := h2
    refine ⟨N₁, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval, h10 i hi]
      rcases lt_or_ge i N₂ with hb | hb
      · rw [h20 i hb]; rfl
      · rw [h21 i hb]; rfl
    · rw [hval, h11 i hi]; simp [combine]
  · obtain ⟨N₁, h10, h11⟩ := h1; obtain ⟨N₂, h20, h21⟩ := h2
    refine ⟨min N₁ N₂, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval, h10 i (lt_of_lt_of_le hi (min_le_left _ _)),
        h20 i (lt_of_lt_of_le hi (min_le_right _ _))]; rfl
    · rw [hval]
      rcases le_total N₁ N₂ with hle | hle
      · rw [h11 i (le_trans (by omega) hi)]; simp [combine]
      · rw [h21 i (le_trans (by omega) hi)]; simp [combine]
  · obtain ⟨N₁, h10, h11⟩ := h1
    refine ⟨N₁, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval, h10 i hi, h2 i]; rfl
    · rw [hval, h11 i hi]; simp [combine]
  · obtain ⟨N₂, h20, h21⟩ := h2
    intro i; rw [hval, h1 i]
    rcases lt_or_ge i N₂ with hb | hb
    · rw [h20 i hb]; rfl
    · rw [h21 i hb]; rfl
  · obtain ⟨N₂, h20, h21⟩ := h2
    refine ⟨N₂, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hval, h1 i, h20 i hi]; rfl
    · rw [hval, h21 i hi]; simp [combine]
  · intro i; rw [hval, h1 i, h2 i]; rfl

/-- **Examples 2.1(3c)**: Kleene disjunction `klor` is computable. -/
theorem isComputablePartial_klor :
    IsComputablePartial (kleeneRep.prod kleeneRep) kleeneRep
      (fun p ↦ .val (Kleene.klor p.1 p.2)) := by
  have hneg : IsComputableMap kleeneRep kleeneRep (Kleene.kneg : Kleene →. Kleene) :=
    isComputablePartial_iff_isComputableMap.mp isComputablePartial_kneg
  have hand : IsComputableMap (kleeneRep.prod kleeneRep) kleeneRep
      ((fun p : Kleene × Kleene ↦ Kleene.kland p.1 p.2) : Kleene × Kleene →. Kleene) :=
    isComputablePartial_iff_isComputableMap.mp isComputablePartial_kland
  have hpair : IsComputableMap (kleeneRep.prod kleeneRep) (kleeneRep.prod kleeneRep)
      ((fun p : Kleene × Kleene ↦ (Kleene.kneg p.1, Kleene.kneg p.2)) :
        Kleene × Kleene →. Kleene × Kleene) :=
    (hneg.comp_total (isComputableMap_fst _ _)).prodMk_total
      (hneg.comp_total (isComputableMap_snd _ _))
  have hcomp := hneg.comp_total (hand.comp_total hpair)
  have heq : (Kleene.kneg ∘ (fun p : Kleene × Kleene ↦ Kleene.kland p.1 p.2) ∘
      fun p : Kleene × Kleene ↦ (Kleene.kneg p.1, Kleene.kneg p.2)) =
      fun p ↦ Kleene.klor p.1 p.2 := by
    ext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [heq] at hcomp
  exact isComputablePartial_of_isComputableMap_total hcomp

/-- **Examples 2.1(4a)**: integer addition is computable. -/
theorem isComputablePartial_intAdd :
    IsComputablePartial (intRep.prod intRep) intRep (fun p ↦ .val (p.1 + p.2)) := by
  let f : ℕ → ℕ → ℕ := fun c₁ c₂ ↦ encodeInt (decodeInt c₁ + decodeInt c₂)
  have hf : Computable₂ f :=
    (computable_encodeInt.comp
      (primrec_int_add.to_comp.comp (computable_decodeInt.comp Computable.fst)
        (computable_decodeInt.comp Computable.snd))).to₂
  refine ⟨fun p ↦ Part.some fun n ↦ f (fstStream p n) (sndStream p n),
    isType2Computable_zipPairStream hf, fun p xy z hxy hz ↦ ?_⟩
  cases hz
  obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq, mem_intRep_iff] at h1
  rw [← sndStream_eq_oddSubseq, mem_intRep_iff] at h2
  refine ⟨_, Part.mem_some _, mem_intRep_iff.mpr fun n ↦ ?_⟩
  have hn1 := h1 n; have hn2 := h2 n
  simp only [intStream_apply, fstStream_apply, sndStream_apply] at hn1 hn2 ⊢
  simp [f, hn1, hn2]

/-- **Examples 2.1(4b)**: integer negation is computable. -/
theorem isComputablePartial_intNeg :
    IsComputablePartial intRep intRep (fun k ↦ .val (-k)) := by
  let f : ℕ → ℕ := fun c ↦ encodeInt (-(decodeInt c))
  have hf : Computable f :=
    computable_encodeInt.comp (primrec_int_neg.to_comp.comp computable_decodeInt)
  refine ⟨fun p ↦ Part.some fun n ↦ f (p n), isType2Computable_mapStream hf,
    fun p k z hkp hz ↦ ?_⟩
  cases hz
  refine ⟨_, Part.mem_some _, mem_intRep_iff.mpr fun n ↦ ?_⟩
  have hn := mem_intRep_iff.mp hkp n
  simp only [intStream_apply] at hn ⊢
  simp [f, hn]

private theorem isComputablePartial_intRelK (R : ℤ → ℤ → Prop) [DecidableRel R]
    (hR : ComputablePred fun p : ℕ × ℕ ↦ R (decodeInt p.1) (decodeInt p.2)) :
    IsComputablePartial (intRep.prod intRep) kleeneRep
      (fun p ↦ .val (if R p.1 p.2 then .tt else .ff)) := by
  let f : ℕ → ℕ → ℕ := fun c₁ c₂ ↦
    if R (decodeInt c₁) (decodeInt c₂) then encodeInt 1 else encodeInt (-1)
  have hf : Computable₂ f :=
    (computable_ite hR (Computable.const (encodeInt 1)) (Computable.const (encodeInt (-1)))).to₂
  refine ⟨fun p ↦ Part.some fun n ↦ f (fstStream p n) (sndStream p n),
    isType2Computable_zipPairStream hf, fun p xy z hxy hz ↦ ?_⟩
  cases hz
  obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq, mem_intRep_iff] at h1
  rw [← sndStream_eq_oddSubseq, mem_intRep_iff] at h2
  refine ⟨_, Part.mem_some _, mem_kleeneRep_iff.mpr ?_⟩
  by_cases hrel : R xy.1 xy.2
  · simp only [hrel, ↓reduceIte]
    exact ⟨0, fun _ h ↦ by omega, fun n _ ↦ by
      have hn1 := h1 n; have hn2 := h2 n
      simp only [intStream_apply, fstStream_apply, sndStream_apply] at hn1 hn2 ⊢
      simp [f, hn1, hn2, hrel]⟩
  · simp only [hrel, ↓reduceIte]
    exact ⟨0, fun _ h ↦ by omega, fun n _ ↦ by
      have hn1 := h1 n; have hn2 := h2 n
      simp only [intStream_apply, fstStream_apply, sndStream_apply] at hn1 hn2 ⊢
      simp [f, hn1, hn2, hrel]⟩

/-- **Examples 2.1(4c)**: Kleene-valued integer equality `intEqK` is computable. -/
theorem isComputablePartial_intEqK :
    IsComputablePartial (intRep.prod intRep) kleeneRep (fun p ↦ .val (intEqK p.1 p.2)) :=
  isComputablePartial_intRelK (· = ·) <|
    Computable.computablePred
      (Primrec.eq.decide.to_comp.comp
        (computable_decodeInt.comp Computable.fst) (computable_decodeInt.comp Computable.snd))

/-- **Examples 2.1(4d)**: Kleene-valued integer order `intLeK` is computable. -/
theorem isComputablePartial_intLeK :
    IsComputablePartial (intRep.prod intRep) kleeneRep (fun p ↦ .val (intLeK p.1 p.2)) :=
  isComputablePartial_intRelK (· ≤ ·) <|
    computablePred_int_le
      (computable_decodeInt.comp Computable.fst) (computable_decodeInt.comp Computable.snd)

private lemma prod_computablyEquiv {X Y : Type*}
    {δX₁ δX₂ : Representation X} {δY₁ δY₂ : Representation Y}
    (hX : δX₁.ComputablyEquiv δX₂) (hY : δY₁.ComputablyEquiv δY₂) :
    (δX₁.prod δY₁).ComputablyEquiv (δX₂.prod δY₂) := by
  rw [Representation.computablyEquiv_iff] at hX hY ⊢
  have hf1 : IsComputableMap (δX₁.prod δY₁) δX₂ ((Prod.fst : X × Y → X) : X × Y →. X) := by
    have h := hX.1.comp (isComputableMap_fst δX₁ δY₁); rwa [PFun.id_comp] at h
  have hf2 : IsComputableMap (δX₁.prod δY₁) δY₂ ((Prod.snd : X × Y → Y) : X × Y →. Y) := by
    have h := hY.1.comp (isComputableMap_snd δX₁ δY₁); rwa [PFun.id_comp] at h
  have hb1 : IsComputableMap (δX₂.prod δY₂) δX₁ ((Prod.fst : X × Y → X) : X × Y →. X) := by
    have h := hX.2.comp (isComputableMap_fst δX₂ δY₂); rwa [PFun.id_comp] at h
  have hb2 : IsComputableMap (δX₂.prod δY₂) δY₁ ((Prod.snd : X × Y → Y) : X × Y →. Y) := by
    have h := hY.2.comp (isComputableMap_snd δX₂ δY₂); rwa [PFun.id_comp] at h
  exact ⟨hf1.prodMk_total hf2, hb1.prodMk_total hb2⟩

/-- **Examples 2.1(5a)**: real addition is computable. -/
theorem isComputablePartial_realAdd :
    IsComputablePartial (realRep.prod realRep) realRep (fun p ↦ .val (p.1 + p.2)) := by
  have heq := prod_computablyEquiv realRep_computablyEquiv_cauchyRepReal
    realRep_computablyEquiv_cauchyRepReal
  have h := (heq.isComputableMap_congr realRep_computablyEquiv_cauchyRepReal).mpr
    isComputableMap_realAdd
  exact isComputablePartial_of_isComputableMap_total h

/-- **Examples 2.1(5b)**: real multiplication is computable. -/
theorem isComputablePartial_realMul :
    IsComputablePartial (realRep.prod realRep) realRep (fun p ↦ .val (p.1 * p.2)) := by
  have heq := prod_computablyEquiv realRep_computablyEquiv_cauchyRepReal
    realRep_computablyEquiv_cauchyRepReal
  have h := (heq.isComputableMap_congr realRep_computablyEquiv_cauchyRepReal).mpr
    isComputableMap_realMul
  exact isComputablePartial_of_isComputableMap_total h

/-- **Examples 2.1(5c)**: real negation is computable. -/
theorem isComputablePartial_realNeg :
    IsComputablePartial realRep realRep (fun x ↦ .val (-x)) := by
  have h := (realRep_computablyEquiv_cauchyRepReal.isComputableMap_congr
    realRep_computablyEquiv_cauchyRepReal).mpr isComputableMap_realNeg
  exact isComputablePartial_of_isComputableMap_total h

/-- Partial multiplicative inverse `x⁻¹` on `ℝ` (`0 ↦ ⊥`, `x ≠ 0 ↦ val x⁻¹`). -/
noncomputable def realInvFlat (x : ℝ) : Flat ℝ :=
  if x = 0 then .bot else .val x⁻¹

/-- **Examples 2.1(5d)**: partial real multiplicative inversion `realInvFlat` is computable. -/
theorem isComputablePartial_realInv :
    IsComputablePartial realRep realRep realInvFlat := by
  let check : List ℕ → ℕ → Option Bool := fun w k ↦
    (w[k]?).map fun c ↦ decide (2 ≤ (decodeInt c).natAbs)
  have hcheck_comp : Computable₂ check :=
    (Computable.option_map (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Primrec.nat_le.decide.to_comp.comp (Computable.const 2)
        (primrec_int_natAbs.to_comp.comp (computable_decodeInt.comp Computable.snd))).to₂).to₂
  have hcheck_cons : IsPrefixConsistent check := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
    have hvc : v[k]? = some c :=
      isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp id) huv hc
    simp [check, hvc]
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    (firstTrue check w).bind fun k ↦
      (w[n + 2 * k + 3]?).map fun c ↦
        let q : ℚ := (decodeInt c : ℚ) * (2 : ℚ) ^ (-((n + 2 * k + 3 : ℕ) : ℤ))
        encodeInt ⌊q⁻¹ * (2 : ℚ) ^ n + (1 / 2 : ℚ)⌋
  have hstep_comp : Computable₂ step := by
    have hft : Computable fun p : List ℕ × ℕ ↦ firstTrue check p.1 :=
      (computable_firstTrue hcheck_comp).comp Computable.fst
    have hidx : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2 + 2 * q.2 + 3 :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))
        (Computable.const 3)
    have hget : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1[q.1.2 + 2 * q.2 + 3]? :=
      Computable.list_getElem?.comp (Computable.fst.comp Computable.fst) hidx
    have hval : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
        let m := r.1.1.2 + 2 * r.1.2 + 3
        let q : ℚ := (decodeInt r.2 : ℚ) * (2 : ℚ) ^ (-(m : ℤ))
        encodeInt ⌊q⁻¹ * (2 : ℚ) ^ r.1.1.2 + (1 / 2 : ℚ)⌋ := by
      have hm : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦ r.1.1.2 + 2 * r.1.2 + 3 :=
        hidx.comp Computable.fst
      have hz : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦ (decodeInt r.2 : ℚ) :=
        computable_rat_ofInt.comp (computable_decodeInt.comp Computable.snd)
      have hexp : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
          -((r.1.1.2 + 2 * r.1.2 + 3 : ℕ) : ℤ) :=
        primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hm)
      have hq : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
          (decodeInt r.2 : ℚ) * (2 : ℚ) ^ (-((r.1.1.2 + 2 * r.1.2 + 3 : ℕ) : ℤ)) :=
        computable_rat_mul.comp hz (computable_rat_zpow.comp (Computable.const (2 : ℚ)) hexp)
      have h2n : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦ (2 : ℚ) ^ r.1.1.2 :=
        computable_rat_pow.comp (Computable.const (2 : ℚ))
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
      have harg : Computable fun r : ((List ℕ × ℕ) × ℕ) × ℕ ↦
          ((decodeInt r.2 : ℚ) *
            (2 : ℚ) ^ (-((r.1.1.2 + 2 * r.1.2 + 3 : ℕ) : ℤ)))⁻¹ * (2 : ℚ) ^ r.1.1.2 +
            (1 / 2 : ℚ) :=
        computable_rat_add.comp (computable_rat_mul.comp (computable_rat_inv.comp hq) h2n)
          (Computable.const (1 / 2 : ℚ))
      exact computable_encodeInt.comp (computable_rat_floor.comp harg)
    exact (Computable.option_bind hft (Computable.option_map hget hval.to₂).to₂).to₂
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.bind_eq_some_iff.mp hb with ⟨k, hk, hrest⟩
    rcases Option.map_eq_some_iff.mp hrest with ⟨c, hc, rfl⟩
    rw [isPrefixConsistent_firstTrue hcheck_cons huv hk, Option.bind_some,
      isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (fun m ↦ m + 2 * k + 3)) huv hc]
    rfl
  let φ := wordMachineOfStep step
  refine ⟨evalWordMachine φ,
    isType2Computable_iff.mpr
      ⟨φ, computable_wordMachineOfStep hstep_comp, hstep_cons.isPrefixMonotone_wordMachineOfStep,
        rfl⟩, fun p x y hxp hfx ↦ ?_⟩
  have hx0 : x ≠ 0 := by intro h0; simp [realInvFlat, h0] at hfx
  have hy : y = x⁻¹ := by
    simp only [realInvFlat, hx0, ↓reduceIte, Flat.val.injEq] at hfx; exact hfx.symm
  subst hy
  have hpos : 0 < |x| := abs_pos.mpr hx0
  have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (show 0 < |x| / 3 by positivity))).exists
  have hK2 : 2 ≤ (intStream p K).natAbs := by
    have hxm := mem_realRep_iff.mp hxp K
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := zpow_pos (by positivity) _
    have habs : |(intStream p K : ℝ)| * (2 : ℝ) ^ (-(K : ℤ)) ≥ |x| - (2 : ℝ) ^ (-(K : ℤ)) := by
      have htri := abs_sub_abs_le_abs_sub x ((intStream p K : ℝ) * (2 : ℝ) ^ (-(K : ℤ)))
      rw [abs_mul, abs_of_pos hpow] at htri
      linarith
    have hgt : 2 * (2 : ℝ) ^ (-(K : ℤ)) < |(intStream p K : ℝ)| * (2 : ℝ) ^ (-(K : ℤ)) := by
      linarith
    have hlt2 : (2 : ℝ) < |(intStream p K : ℝ)| := by nlinarith
    have hcast : ((intStream p K).natAbs : ℝ) = |(intStream p K : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast] at hlt2
    exact Nat.le_of_lt (by exact_mod_cast hlt2)
  have hex : ∃ k : ℕ, 2 ≤ (intStream p k).natAbs := ⟨K, hK2⟩
  let k0 : ℕ := Nat.find hex
  have hk0 : 2 ≤ (intStream p k0).natAbs := Nat.find_spec hex
  have hk0_min : ∀ j < k0, ¬ (2 ≤ (intStream p j).natAbs) := fun j hj ↦ Nat.find_min hex hj
  have hft_at : ∀ N, k0 < N → firstTrue check (prefixWord p N) = some k0 := fun N hN ↦ by
    rw [firstTrue_eq_some_iff]
    refine ⟨by simpa using hN, ?_, fun j hj ↦ ?_⟩
    · have hlt : k0 < (prefixWord p N).length := by simpa using hN
      simp only [check, List.getElem?_eq_getElem hlt, getElem_prefixWord, Option.map_some,
        Option.some.injEq, decide_eq_true_eq]
      exact hk0
    · have hlt : j < (prefixWord p N).length := by simpa using lt_trans hj hN
      simp only [check, List.getElem?_eq_getElem hlt, getElem_prefixWord, Option.map_some,
        Option.some.injEq]
      exact decide_eq_false (hk0_min j hj)
  let qseq : ℕ → ℕ := fun n ↦
    let m := n + 2 * k0 + 3
    let q : ℚ := (intStream p m : ℚ) * (2 : ℚ) ^ (-(m : ℤ))
    encodeInt ⌊q⁻¹ * (2 : ℚ) ^ n + (1 / 2 : ℚ)⌋
  refine ⟨qseq, hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_,
    mem_realRep_iff.mpr fun n ↦ ?_⟩
  · let N := n + 2 * k0 + 4
    refine ⟨N, ?_⟩
    have h1 : k0 < N := by omega
    have h2 : n + 2 * k0 + 3 < (prefixWord p N).length := by simp [N]
    simp only [step, hft_at N h1, Option.bind_some, List.getElem?_eq_getElem h2, getElem_prefixWord,
      Option.map_some, qseq, intStream_apply]
  · set m := n + 2 * k0 + 3
    set q : ℚ := (intStream p m : ℚ) * (2 : ℚ) ^ (-(m : ℤ))
    set a : ℤ := ⌊q⁻¹ * (2 : ℚ) ^ n + (1 / 2 : ℚ)⌋
    have hqseq : intStream qseq n = a := by simp [qseq, m, q, a]
    rw [hqseq]
    have hx_lb : (2 : ℝ) ^ (-(k0 : ℤ)) ≤ |x| := by
      have hxm := mem_realRep_iff.mp hxp k0
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(k0 : ℤ)) := zpow_pos (by positivity) _
      have htri := abs_sub_abs_le_abs_sub ((intStream p k0 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ))) x
      rw [abs_sub_comm, abs_mul, abs_of_pos hpow] at htri
      have h2le : (2 : ℝ) ≤ |(intStream p k0 : ℝ)| := by
        have hcast : ((intStream p k0).natAbs : ℝ) = |(intStream p k0 : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [← hcast]; exact_mod_cast hk0
      nlinarith
    have hxq : |x - (q : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
      have h := mem_realRep_iff.mp hxp m
      simpa [q] using h
    have hpow_m_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ)) := by
      have hm1 : -(m : ℤ) ≤ -(k0 : ℤ) + (-1 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(m : ℤ)) ≤ (2 : ℝ) ^ (-(k0 : ℤ) + (-1 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) hm1
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ)) := by
            rw [zpow_add₀ (by norm_num)]; norm_num; ring
    have hq_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ)) ≤ |(q : ℝ)| := by
      have htri := abs_sub_abs_le_abs_sub x (q : ℝ)
      linarith
    have hq0 : (q : ℝ) ≠ 0 := by
      have hposk : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ)) :=
        mul_pos (by norm_num) (zpow_pos (by norm_num) _)
      exact abs_pos.mp (lt_of_lt_of_le hposk hq_lb)
    have hinv_diff : |x⁻¹ - (q : ℝ)⁻¹| ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      have heq : x⁻¹ - (q : ℝ)⁻¹ = ((q : ℝ) - x) / (x * (q : ℝ)) := by field_simp
      rw [heq, abs_div, abs_sub_comm, abs_mul]
      have hprod_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * k0 : ℤ)) ≤ |x| * |(q : ℝ)| := by
        have h1 := mul_le_mul hx_lb hq_lb
          (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _)) (abs_nonneg x)
        have h2 : (2 : ℝ) ^ (-(k0 : ℤ)) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℤ))) =
            (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * k0 : ℤ)) := by
          have : -(2 * k0 : ℤ) = -(k0 : ℤ) + -(k0 : ℤ) := by omega
          rw [this, zpow_add₀ (by norm_num)]; ring
        linarith
      rw [div_le_iff₀ (mul_pos (abs_pos.mpr hx0) (abs_pos.mpr hq0))]
      have hrhs : (2 : ℝ) ^ (-(m : ℤ)) =
          ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * k0 : ℤ))) := by
        have hm_eq : -(m : ℤ) = -(n : ℤ) + -(2 * k0 : ℤ) + (-3 : ℤ) := by omega
        rw [hm_eq, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
        norm_num; ring
      calc |x - (q : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := hxq
        _ = ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 * k0 : ℤ))) := hrhs
        _ ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * (|x| * |(q : ℝ)|) :=
            mul_le_mul_of_nonneg_left hprod_lb
              (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) _))
    have hfl1Q : (a : ℚ) ≤ q⁻¹ * (2 : ℚ) ^ n + (1 / 2 : ℚ) := Int.floor_le _
    have hfl2Q : q⁻¹ * (2 : ℚ) ^ n + (1 / 2 : ℚ) < (a : ℚ) + 1 := Int.lt_floor_add_one _
    have hfl1 : (a : ℝ) ≤ (q : ℝ)⁻¹ * (2 : ℝ) ^ n + 1 / 2 := by
      have := Rat.cast_le (K := ℝ).mpr hfl1Q; simpa using this
    have hfl2 : (q : ℝ)⁻¹ * (2 : ℝ) ^ n + 1 / 2 < (a : ℝ) + 1 := by
      have := Rat.cast_lt (K := ℝ).mpr hfl2Q; simpa using this
    have hpow_n : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by positivity) _
    have hmul_n : (q : ℝ)⁻¹ * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = (q : ℝ)⁻¹ := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero,
        mul_one]
    have hqa : |(q : ℝ)⁻¹ - (a : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [abs_le]; constructor <;> nlinarith
    have htri : |x⁻¹ - (a : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| ≤
        |x⁻¹ - (q : ℝ)⁻¹| + |(q : ℝ)⁻¹ - (a : ℝ) * (2 : ℝ) ^ (-(n : ℤ))| := by
      have : x⁻¹ - (a : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
          (x⁻¹ - (q : ℝ)⁻¹) + ((q : ℝ)⁻¹ - (a : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := by ring
      rw [this]; exact abs_add_le _ _
    linarith

/-- **Examples 2.1(6)**: precision embedding `ι(p) = 2^p` is computable. -/
theorem isComputablePartial_iota :
    IsComputablePartial intRep realRep (fun k ↦ .val (iota k)) := by
  let entry : ℤ → ℕ → ℤ := fun k n ↦
    if 0 ≤ k + (n : ℤ) then ((2 : ℕ) ^ (k + (n : ℤ)).toNat : ℤ) else 0
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    (w[0]?).map fun c ↦ encodeInt (entry (decodeInt c) n)
  have hcomp : Computable₂ step := by
    have hget : Computable fun p : List ℕ × ℕ ↦ p.1[0]? :=
      Computable.list_getElem?.comp Computable.fst (Computable.const 0)
    have hsum : Computable fun q : (List ℕ × ℕ) × ℕ ↦ decodeInt q.2 + (q.1.2 : ℤ) :=
      primrec_int_add.to_comp.comp (computable_decodeInt.comp Computable.snd)
        (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.fst))
    have hnonneg : ComputablePred fun q : (List ℕ × ℕ) × ℕ ↦ 0 ≤ decodeInt q.2 + (q.1.2 : ℤ) :=
      computablePred_int_le (Computable.const (0 : ℤ)) hsum
    have hpow2_nat : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        (2 : ℕ) ^ (decodeInt q.2 + (q.1.2 : ℤ)).natAbs := by
      have hrec : Computable fun q : (List ℕ × ℕ) × ℕ ↦
          Nat.rec (motive := fun _ ↦ ℕ) 1 (fun _ ih ↦ 2 * ih)
            (decodeInt q.2 + (q.1.2 : ℤ)).natAbs :=
        Computable.nat_rec (primrec_int_natAbs.to_comp.comp hsum) (Computable.const 1)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.snd.comp Computable.snd)).to₂
      refine hrec.of_eq fun q ↦ ?_
      generalize (decodeInt q.2 + (q.1.2 : ℤ)).natAbs = e
      induction e with
      | zero => rfl
      | succ e ih => change 2 * _ = 2 ^ (e + 1); rw [ih, pow_succ']
    have hpow2 : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        ((2 : ℕ) ^ (decodeInt q.2 + (q.1.2 : ℤ)).natAbs : ℤ) :=
      primrec_int_ofNat.to_comp.comp hpow2_nat
    have hfn : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        encodeInt (entry (decodeInt q.2) q.1.2) := by
      refine (computable_encodeInt.comp
        (computable_ite hnonneg hpow2 (Computable.const (0 : ℤ)))).of_eq fun q ↦ ?_
      dsimp only [entry]
      split_ifs with h
      · have hto : (decodeInt q.2 + (q.1.2 : ℤ)).toNat =
            (decodeInt q.2 + (q.1.2 : ℤ)).natAbs := by omega
        rw [hto]
      · rfl
    exact (Computable.option_map hget hfn.to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    rcases Option.map_eq_some_iff.mp hb with ⟨c, hc, rfl⟩
    have hvc : v[0]? = some c := by
      obtain ⟨h0, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le h0 huv.length_le), huv.getElem h0]
    simp [step, hvc]
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hcomp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p k y hkp hy ↦ ?_⟩
  cases hy
  refine ⟨fun n ↦ encodeInt (entry k n),
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ⟨1, ?_⟩,
    mem_realRep_iff.mpr fun n ↦ ?_⟩
  · have hk0 : decodeInt (p 0) = k := mem_intRep_iff.mp hkp 0
    simp [step, hk0]
  · simp only [intStream_apply, decodeInt_encodeInt, iota_def, entry]
    split_ifs with h
    · have hnat : ((k + (n : ℤ)).toNat : ℤ) = k + (n : ℤ) := Int.toNat_of_nonneg h
      have hpow : (((2 : ℕ) ^ (k + (n : ℤ)).toNat : ℤ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
          (2 : ℝ) ^ k := by
        push_cast
        rw [← zpow_natCast, hnat, ← zpow_add₀ (by norm_num)]
        congr 1; omega
      rw [hpow, sub_self, abs_zero]
      exact zpow_nonneg (by positivity) _
    · push Not at h
      simp only [Int.cast_zero, zero_mul, sub_zero,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) k)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **Examples 2.1(7)**: Kleene-valued real comparison `ercLt` (`⋖`) is computable. -/
theorem isComputablePartial_ercLt :
    IsComputablePartial (realRep.prod realRep) kleeneRep (fun p ↦ .val (ercLt p.1 p.2)) := by
  let sepCode : ℤ → ℤ → ℤ := fun a b ↦
    if a + 2 < b then 1 else if b + 2 < a then -1 else 0
  let evalAt : List ℕ → ℕ → ℤ := fun w n ↦
    Nat.rec (motive := fun _ ↦ ℤ) 0
      (fun j prev ↦
        if prev ≠ 0 then prev
        else
          let a := decodeInt (w.getD (2 * j) 0)
          let b := decodeInt (w.getD (2 * j + 1) 0)
          sepCode a b)
      (n + 1)
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    bif decide (2 * n + 2 ≤ w.length) then some (encodeInt (evalAt w n)) else none
  have hsep_comp : Computable₂ sepCode := by
    have hlt1 : ComputablePred fun p : ℤ × ℤ ↦ p.1 + 2 < p.2 :=
      computablePred_int_lt (primrec_int_add.to_comp.comp Computable.fst (Computable.const 2))
        Computable.snd
    have hlt2 : ComputablePred fun p : ℤ × ℤ ↦ p.2 + 2 < p.1 :=
      computablePred_int_lt (primrec_int_add.to_comp.comp Computable.snd (Computable.const 2))
        Computable.fst
    exact (computable_ite hlt1 (Computable.const (1 : ℤ))
      (computable_ite hlt2 (Computable.const (-1 : ℤ)) (Computable.const (0 : ℤ)))).to₂
  have heval_comp : Computable₂ evalAt := by
    have hbody : Computable fun q : List ℕ × (ℕ × ℤ) ↦
        if q.2.2 ≠ 0 then q.2.2
        else sepCode (decodeInt (q.1.getD (2 * q.2.1) 0))
          (decodeInt (q.1.getD (2 * q.2.1 + 1) 0)) := by
      have hne : ComputablePred fun q : List ℕ × (ℕ × ℤ) ↦ q.2.2 ≠ 0 :=
        (Computable.computablePred
          (Primrec.eq.decide.to_comp.comp
            (Computable.snd.comp Computable.snd) (Computable.const (0 : ℤ)))).not
      have ha : Computable fun q : List ℕ × (ℕ × ℤ) ↦ decodeInt (q.1.getD (2 * q.2.1) 0) :=
        computable_decodeInt.comp
          ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
            (Primrec.nat_mul.to_comp.comp (Computable.const 2)
              (Computable.fst.comp Computable.snd)))
      have hb : Computable fun q : List ℕ × (ℕ × ℤ) ↦ decodeInt (q.1.getD (2 * q.2.1 + 1) 0) :=
        computable_decodeInt.comp
          ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
            (Computable.succ.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 2)
                (Computable.fst.comp Computable.snd))))
      exact computable_ite hne (Computable.snd.comp Computable.snd) (hsep_comp.comp ha hb)
    exact (Computable.nat_rec (Computable.succ.comp Computable.snd) (Computable.const (0 : ℤ))
      (hbody.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂).to₂
  have hstep_comp : Computable₂ step := by
    have hcond : Computable fun p : List ℕ × ℕ ↦ decide (2 * p.2 + 2 ≤ p.1.length) :=
      Primrec.nat_le.decide.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd) (Computable.const 2))
        (Computable.list_length.comp Computable.fst)
    exact (Computable.cond hcond
      (Computable.option_some.comp (computable_encodeInt.comp heval_comp))
      (Computable.const none)).to₂
  have heval_pref : ∀ ⦃u v : List ℕ⦄, u <+: v → ∀ m, 2 * m ≤ u.length →
      Nat.rec (motive := fun _ ↦ ℤ) 0
        (fun j prev ↦ if prev ≠ 0 then prev
          else sepCode (decodeInt (u.getD (2 * j) 0))
            (decodeInt (u.getD (2 * j + 1) 0))) m =
      Nat.rec (motive := fun _ ↦ ℤ) 0
        (fun j prev ↦ if prev ≠ 0 then prev
          else sepCode (decodeInt (v.getD (2 * j) 0))
            (decodeInt (v.getD (2 * j + 1) 0))) m := by
    intro u v huv m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hprev := ih (by omega)
      have h1 : 2 * m < u.length := by omega
      have h2 : 2 * m + 1 < u.length := by omega
      have h1v : 2 * m < v.length := lt_of_lt_of_le h1 huv.length_le
      have h2v : 2 * m + 1 < v.length := lt_of_lt_of_le h2 huv.length_le
      have he1 : u.getD (2 * m) 0 = v.getD (2 * m) 0 := by
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h1v, huv.getElem h1]
      have he2 : u.getD (2 * m + 1) 0 = v.getD (2 * m + 1) 0 := by
        rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h2v, huv.getElem h2]
      dsimp only
      rw [hprev, he1, he2]
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    dsimp only [step] at hb ⊢
    cases hd : decide (2 * n + 2 ≤ u.length)
    · simp [hd] at hb
    · have hle : 2 * n + 2 ≤ u.length := of_decide_eq_true hd
      have hlev : 2 * n + 2 ≤ v.length := hle.trans huv.length_le
      simp only [hd, Bool.cond_true] at hb
      simp only [decide_eq_true hlev, Bool.cond_true]
      rw [← hb]
      exact congrArg (some ∘ encodeInt) (heval_pref huv (n + 1) (by omega)).symm
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hstep_comp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p xy z hxy hz ↦ ?_⟩
  cases hz
  rcases xy with ⟨x, y⟩
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq, mem_realRep_iff] at hx
  rw [← sndStream_eq_oddSubseq, mem_realRep_iff] at hy
  let out : ℕ → ℤ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℤ) 0
      (fun j prev ↦ if prev ≠ 0 then prev
        else sepCode (intStream (fstStream p) j) (intStream (sndStream p) j)) (n + 1)
  have hout_eq : ∀ n, evalAt (prefixWord p (2 * n + 2)) n = out n := fun n ↦ by
    suffices ∀ m ≤ n + 1,
        Nat.rec (motive := fun _ ↦ ℤ) 0
          (fun j prev ↦ if prev ≠ 0 then prev
            else sepCode (decodeInt ((prefixWord p (2 * n + 2)).getD (2 * j) 0))
              (decodeInt ((prefixWord p (2 * n + 2)).getD (2 * j + 1) 0))) m =
        Nat.rec (motive := fun _ ↦ ℤ) 0
          (fun j prev ↦ if prev ≠ 0 then prev
            else sepCode (intStream (fstStream p) j) (intStream (sndStream p) j)) m from
      this (n + 1) le_rfl
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only
      rw [ih (by omega), getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]
      simp [intStream_apply, fstStream_apply, sndStream_apply]
  have hsep_sound_lt : ∀ j, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) = 1 →
      x < y := by
    intro j hj
    dsimp only [sepCode] at hj
    split_ifs at hj with h1 h2
    · have hxj := (abs_le.mp (hx j)).2
      have hyj := (abs_le.mp (hy j)).1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by positivity) _
      have h1R : (intStream (fstStream p) j : ℝ) + 2 < (intStream (sndStream p) j : ℝ) := by
        exact_mod_cast h1
      nlinarith
    · norm_num at hj
  have hsep_sound_gt : ∀ j, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) = -1 →
      y < x := by
    intro j hj
    dsimp only [sepCode] at hj
    split_ifs at hj with h1 h2
    have hxj := (abs_le.mp (hx j)).1
    have hyj := (abs_le.mp (hy j)).2
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℤ)) := zpow_pos (by positivity) _
    have h2R : (intStream (sndStream p) j : ℝ) + 2 < (intStream (fstStream p) j : ℝ) := by
      exact_mod_cast h2
    nlinarith
  have hout_zero : ∀ k, (∀ j ≤ k, sepCode (intStream (fstStream p) j)
      (intStream (sndStream p) j) = 0) → out k = 0 := by
    intro k
    induction k with
    | zero =>
      intro h
      change (if (0 : ℤ) ≠ 0 then (0 : ℤ) else sepCode _ _) = 0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact h 0 le_rfl
    | succ k ih =>
      intro h
      have hprev : out k = 0 := ih fun j hj ↦ h j (Nat.le_succ_of_le hj)
      change (if out k ≠ 0 then out k
        else sepCode (intStream (fstStream p) (k + 1)) (intStream (sndStream p) (k + 1))) = 0
      rw [hprev]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact h (k + 1) le_rfl
  have hout_sticky : ∀ n v, v ≠ 0 → out n = v → ∀ m ≥ n, out m = v := by
    intro n v hv hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact hn
    | succ k _ ih =>
      change (if out k ≠ 0 then out k else _) = v
      rw [ih]; simp [hv]
  refine ⟨natStreamOfInt out,
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦
      ⟨2 * n + 2, by simp [step, hout_eq n]⟩,
    mem_kleeneRep_iff.mpr ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have herc : ercLt x y = .tt := by simp [ercLt_def, hlt]
    rw [herc]
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    obtain ⟨J, hJ⟩ := (htend.eventually (gt_mem_nhds (show 0 < (y - x) / 4 by linarith))).exists
    have hsepJ : sepCode (intStream (fstStream p) J) (intStream (sndStream p) J) = 1 := by
      have hxJ := (abs_le.mp (hx J)).1
      have hyJ := (abs_le.mp (hy J)).2
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(J : ℤ)) := zpow_pos (by positivity) _
      have hR : (intStream (fstStream p) J : ℝ) + 2 < (intStream (sndStream p) J : ℝ) := by
        nlinarith
      have hZ : intStream (fstStream p) J + 2 < intStream (sndStream p) J := by exact_mod_cast hR
      simp only [sepCode, hZ, ↓reduceIte]
    have hex : ∃ j, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) ≠ 0 :=
      ⟨J, by rw [hsepJ]; decide⟩
    let j0 := Nat.find hex
    have hj0_ne : sepCode (intStream (fstStream p) j0) (intStream (sndStream p) j0) ≠ 0 :=
      Nat.find_spec hex
    have hj0_min : ∀ j < j0, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) = 0 :=
      fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
    have hj0_eq1 : sepCode (intStream (fstStream p) j0) (intStream (sndStream p) j0) = 1 := by
      dsimp only [sepCode] at hj0_ne ⊢
      split_ifs at hj0_ne ⊢ with h1 h2
      · rfl
      · exfalso
        have hgt' : y < x := hsep_sound_gt j0 (by simp only [sepCode, h1, h2, ↓reduceIte])
        linarith
      · exact absurd rfl hj0_ne
    have hout_j0 : out j0 = 1 := by
      cases hjeq : j0 with
      | zero =>
        change (if (0 : ℤ) ≠ 0 then (0 : ℤ) else sepCode _ _) = 1
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rwa [hjeq] at hj0_eq1
      | succ k =>
        have hprev : out k = 0 := hout_zero k fun j hj ↦ hj0_min j (by omega)
        change (if out k ≠ 0 then out k else _) = 1
        rw [hprev]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rwa [hjeq] at hj0_eq1
    refine ⟨j0, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [intStream_natStreamOfInt]
      exact hout_zero i fun j hj ↦ hj0_min j (lt_of_le_of_lt hj hi)
    · rw [intStream_natStreamOfInt]
      exact hout_sticky j0 1 (by decide) hout_j0 i hi
  · have herc : ercLt x x = .uu := by simp [ercLt_def]
    rw [herc]
    intro i; rw [intStream_natStreamOfInt]
    refine hout_zero i fun j _ ↦ ?_
    by_contra hne
    dsimp only [sepCode] at hne
    split_ifs at hne with h1 h2
    · exact lt_irrefl x (hsep_sound_lt j (by simp only [sepCode, h1, ↓reduceIte]))
    · exact lt_irrefl x (hsep_sound_gt j (by simp only [sepCode, h1, h2, ↓reduceIte]))
    · exact hne rfl
  · have herc : ercLt x y = .ff := by simp [ercLt_def, not_lt.mpr hgt.le, hgt]
    rw [herc]
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
    obtain ⟨J, hJ⟩ := (htend.eventually (gt_mem_nhds (show 0 < (x - y) / 4 by linarith))).exists
    have hsepJ : sepCode (intStream (fstStream p) J) (intStream (sndStream p) J) = -1 := by
      have hxJ := (abs_le.mp (hx J)).2
      have hyJ := (abs_le.mp (hy J)).1
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(J : ℤ)) := zpow_pos (by positivity) _
      have hR : (intStream (sndStream p) J : ℝ) + 2 < (intStream (fstStream p) J : ℝ) := by
        nlinarith
      have hZ : intStream (sndStream p) J + 2 < intStream (fstStream p) J := by exact_mod_cast hR
      have hnot : ¬ (intStream (fstStream p) J + 2 < intStream (sndStream p) J) := by omega
      simp only [sepCode, hnot, hZ, ↓reduceIte]
    have hex : ∃ j, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) ≠ 0 :=
      ⟨J, by rw [hsepJ]; decide⟩
    let j0 := Nat.find hex
    have hj0_ne : sepCode (intStream (fstStream p) j0) (intStream (sndStream p) j0) ≠ 0 :=
      Nat.find_spec hex
    have hj0_min : ∀ j < j0, sepCode (intStream (fstStream p) j) (intStream (sndStream p) j) = 0 :=
      fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
    have hj0_eq : sepCode (intStream (fstStream p) j0) (intStream (sndStream p) j0) = -1 := by
      dsimp only [sepCode] at hj0_ne ⊢
      split_ifs at hj0_ne ⊢ with h1 h2
      · exfalso
        have hlt' : x < y := hsep_sound_lt j0 (by simp only [sepCode, h1, ↓reduceIte])
        linarith
      · rfl
      · exact absurd rfl hj0_ne
    have hout_j0 : out j0 = -1 := by
      cases hjeq : j0 with
      | zero =>
        change (if (0 : ℤ) ≠ 0 then (0 : ℤ) else sepCode _ _) = -1
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rwa [hjeq] at hj0_eq
      | succ k =>
        have hprev : out k = 0 := hout_zero k fun j hj ↦ hj0_min j (by omega)
        change (if out k ≠ 0 then out k else _) = -1
        rw [hprev]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        rwa [hjeq] at hj0_eq
    refine ⟨j0, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [intStream_natStreamOfInt]
      exact hout_zero i fun j hj ↦ hj0_min j (lt_of_le_of_lt hj hi)
    · rw [intStream_natStreamOfInt]
      exact hout_sticky j0 (-1) (by decide) hout_j0 i hi

/-- **Examples 2.1(8a)**: partial array projection `semproj : X^d × ℤ → Flat X` is computable. -/
theorem isComputablePartial_semproj {d : ℕ} {X : Type*} (δ : Representation X) :
    IsComputablePartial ((finRep (fun _ : Fin d ↦ δ)).prod intRep) δ
      (fun p ↦ PlotkinFlat.semproj p.1 p.2) := by
  let step : List ℕ → ℕ → Option ℕ := fun w k ↦
    (w[1]?).bind fun c ↦
      let m := decodeInt c
      if 0 ≤ m ∧ m < d then w[2 * Nat.pair m.toNat k]? else none
  have hcomp : Computable₂ step := by
    have h1 : Computable fun p : List ℕ × ℕ ↦ p.1[1]? :=
      Computable.list_getElem?.comp Computable.fst (Computable.const 1)
    have hm : Computable fun q : (List ℕ × ℕ) × ℕ ↦ decodeInt q.2 :=
      computable_decodeInt.comp Computable.snd
    have hcond : ComputablePred fun q : (List ℕ × ℕ) × ℕ ↦
        0 ≤ decodeInt q.2 ∧ decodeInt q.2 < (d : ℤ) :=
      computablePred_and (computablePred_int_le (Computable.const (0 : ℤ)) hm)
        (computablePred_int_lt hm (Computable.const (d : ℤ)))
    have hget : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        q.1.1[2 * Nat.pair (decodeInt q.2).natAbs q.1.2]? :=
      Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec₂.natPair.to_comp.comp (primrec_int_natAbs.to_comp.comp hm)
            (Computable.snd.comp Computable.fst)))
    have hinner : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        if 0 ≤ decodeInt q.2 ∧ decodeInt q.2 < (d : ℤ) then
          q.1.1[2 * Nat.pair (decodeInt q.2).toNat q.1.2]?
        else none := by
      refine (computable_ite hcond hget (Computable.const none)).of_eq fun q ↦ ?_
      split_ifs with h
      · have hto : (decodeInt q.2).toNat = (decodeInt q.2).natAbs := by omega
        rw [hto]
      · rfl
    exact (Computable.option_bind h1 hinner.to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.bind_eq_some_iff.mp hb with ⟨c, hc, hrest⟩
    have hv1 : v[1]? = some c := by
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le h1 huv.length_le), huv.getElem h1]
    rw [hv1, Option.bind_some]
    split_ifs at hrest ⊢ with h
    exact isPrefixConsistent_iff.mp
      (isPrefixConsistent_getElem?_comp (fun j ↦ 2 * Nat.pair (decodeInt c).toNat j))
      huv hrest
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hcomp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p am y ham hy ↦ ?_⟩
  rcases am with ⟨a, m⟩
  obtain ⟨ha, hm⟩ := Representation.mem_prod_iff.mp ham
  rw [← fstStream_eq_evenSubseq, mem_finRep_iff] at ha
  rw [← sndStream_eq_oddSubseq, mem_intRep_iff] at hm
  simp only [PlotkinFlat.semproj_def] at hy
  split_ifs at hy with hbound
  cases hy
  let idx : Fin d := ⟨m.toNat, by omega⟩
  refine ⟨untupleStream (fstStream p) idx.val,
    hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun k ↦ ?_, ha.1 idx⟩
  let N := max 2 (2 * Nat.pair m.toNat k + 1)
  refine ⟨N, ?_⟩
  have h1 : 1 < (prefixWord p N).length := by simp [N]
  have h2 : 2 * Nat.pair m.toNat k < (prefixWord p N).length := by simp [N]
  have hm0 : decodeInt (p 1) = m := by
    have := hm 0; simpa [intStream_apply, sndStream_apply] using this
  simp [step, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, hm0, hbound, idx]

/-- **Examples 2.1(8b)**: partial array update `semupdate : X^d × ℤ × X → Flat X^d` is
computable. -/
theorem isComputablePartial_semupdate {d : ℕ} {X : Type*} (δ : Representation X) :
    IsComputablePartial (((finRep (fun _ : Fin d ↦ δ)).prod intRep).prod δ)
      (finRep (fun _ : Fin d ↦ δ))
      (fun p ↦ PlotkinFlat.semupdate p.1.1 p.1.2 p.2) := by
  let step : List ℕ → ℕ → Option ℕ := fun w idx ↦
    (w[2]?).bind fun c ↦
      let m := decodeInt c
      if 0 ≤ m ∧ m < d then
        if idx.unpair.1 < d then
          if idx.unpair.1 = m.toNat then w[2 * idx.unpair.2 + 1]?
          else w[4 * idx]?
        else some 0
      else none
  have hcomp : Computable₂ step := by
    have h2 : Computable fun p : List ℕ × ℕ ↦ p.1[2]? :=
      Computable.list_getElem?.comp Computable.fst (Computable.const 2)
    have hm : Computable fun q : (List ℕ × ℕ) × ℕ ↦ decodeInt q.2 :=
      computable_decodeInt.comp Computable.snd
    have hcond : ComputablePred fun q : (List ℕ × ℕ) × ℕ ↦
        0 ≤ decodeInt q.2 ∧ decodeInt q.2 < (d : ℤ) :=
      computablePred_and (computablePred_int_le (Computable.const (0 : ℤ)) hm)
        (computablePred_int_lt hm (Computable.const (d : ℤ)))
    have hlt_d : ComputablePred fun q : (List ℕ × ℕ) × ℕ ↦ q.1.2.unpair.1 < d :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
          (Computable.const d))
    have heq_m : ComputablePred fun q : (List ℕ × ℕ) × ℕ ↦
        q.1.2.unpair.1 = (decodeInt q.2).natAbs :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
          (primrec_int_natAbs.to_comp.comp hm))
    have hv : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1[2 * q.1.2.unpair.2 + 1]? :=
      Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (Computable.succ.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))))
    have ha : Computable fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1[4 * q.1.2]? :=
      Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) (Computable.snd.comp Computable.fst))
    have hinner : Computable fun q : (List ℕ × ℕ) × ℕ ↦
        if 0 ≤ decodeInt q.2 ∧ decodeInt q.2 < (d : ℤ) then
          if q.1.2.unpair.1 < d then
            if q.1.2.unpair.1 = (decodeInt q.2).toNat then
              q.1.1[2 * q.1.2.unpair.2 + 1]?
            else q.1.1[4 * q.1.2]?
          else some 0
        else none := by
      refine (computable_ite hcond
        (computable_ite hlt_d (computable_ite heq_m hv ha) (Computable.const (some 0)))
        (Computable.const none)).of_eq fun q ↦ ?_
      by_cases h1 : 0 ≤ decodeInt q.2 ∧ decodeInt q.2 < (d : ℤ)
      · have hto : (decodeInt q.2).toNat = (decodeInt q.2).natAbs := by omega
        by_cases h2 : q.1.2.unpair.1 < d
        · by_cases h3 : q.1.2.unpair.1 = (decodeInt q.2).natAbs <;> simp [h1, h2, h3, hto]
        · simp [h1, h2]
      · simp [h1]
    exact (Computable.option_bind h2 hinner.to₂).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [step] at hb ⊢
    rcases Option.bind_eq_some_iff.mp hb with ⟨c, hc, hrest⟩
    have hv2 : v[2]? = some c := by
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hc
      rw [List.getElem?_eq_getElem (lt_of_lt_of_le h2 huv.length_le), huv.getElem h2]
    rw [hv2, Option.bind_some]
    split_ifs at hrest ⊢
    · exact isPrefixConsistent_iff.mp
        (isPrefixConsistent_getElem?_comp (fun i ↦ 2 * i.unpair.2 + 1)) huv hrest
    · exact isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp (4 * ·)) huv hrest
    · exact hrest
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hcomp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p amv y hamv hy ↦ ?_⟩
  rcases amv with ⟨⟨a, m⟩, v⟩
  obtain ⟨ham, hv⟩ := Representation.mem_prod_iff.mp hamv
  obtain ⟨ha, hm⟩ := Representation.mem_prod_iff.mp ham
  rw [← fstStream_eq_evenSubseq, mem_finRep_iff] at ha
  rw [← sndStream_eq_oddSubseq, ← fstStream_eq_evenSubseq, mem_intRep_iff] at hm
  rw [← sndStream_eq_oddSubseq] at hv
  simp only [PlotkinFlat.semupdate_def] at hy
  split_ifs at hy with hbound
  cases hy
  let out : ℕ → ℕ := fun idx ↦
    if idx.unpair.1 < d then
      if idx.unpair.1 = m.toNat then sndStream p idx.unpair.2
      else fstStream (fstStream p) idx
    else 0
  have hm0 : decodeInt (p 2) = m := by
    have := hm 0; simpa [intStream_apply, fstStream_apply, sndStream_apply] using this
  refine ⟨out, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ?_,
    mem_finRep_iff.mpr ⟨fun j ↦ ?_, fun k hk n ↦ ?_⟩⟩
  · let N := max 3 (max (2 * idx.unpair.2 + 2) (4 * idx + 1))
    refine ⟨N, ?_⟩
    have h2 : 2 < (prefixWord p N).length := by simp [N]
    have h1 : 2 * idx.unpair.2 + 1 < (prefixWord p N).length := by simp [N]
    have h4 : 4 * idx < (prefixWord p N).length := by simp [N]
    have hp4 : p (4 * idx) = fstStream (fstStream p) idx := by
      simp only [fstStream_apply]; congr 1; omega
    simp only [step, List.getElem?_eq_getElem h2, getElem_prefixWord, Option.bind_some, hm0,
      hbound, and_self, ↓reduceIte, out]
    split_ifs
    · simp [List.getElem?_eq_getElem h1, sndStream_apply]
    · simp [List.getElem?_eq_getElem h4, hp4]
    · rfl
  · by_cases hjm : j.val = m.toNat
    · have hmlt : m.toNat < d := by omega
      have heq : untupleStream out j.val = sndStream p := by
        ext n; simp [out, hjm, hmlt]
      have hjeq : j = ⟨m.toNat, by omega⟩ := Fin.ext hjm
      rw [heq, hjeq]; simpa using hv
    · have heq : untupleStream out j.val = untupleStream (fstStream (fstStream p)) j.val := by
        ext n; simp [out, j.isLt, hjm]
      have hjne : j ≠ ⟨m.toNat, by omega⟩ := fun h ↦ hjm (congrArg Fin.val h)
      rw [heq]; simpa [hjne] using ha.1 j
  · simp [out, not_lt.mpr hk]

/-- **Examples 2.1(9a)**: total heterogeneous projection `semproj_i` on `finRep` is computable. -/
theorem isComputablePartial_semprojFin {n : ℕ} {X : Fin n → Type*}
    (δ : ∀ i : Fin n, Representation (X i)) (i : Fin n) :
    IsComputablePartial (finRep δ) (δ i) (fun x ↦ .val (x i)) := by
  refine ⟨fun p ↦ Part.some (untupleStream p i.val), isType2Computable_untupleStream i.val,
    fun p x y hxp hy ↦ ?_⟩
  cases hy
  exact ⟨untupleStream p i.val, Part.mem_some _, (mem_finRep_iff.mp hxp).1 i⟩

/-- **Examples 2.1(9b)**: total heterogeneous update `semupdate_i` on `finRep` is computable. -/
theorem isComputablePartial_semupdateFin {n : ℕ} {X : Fin n → Type*}
    (δ : ∀ i : Fin n, Representation (X i)) (i : Fin n) [DecidableEq (Fin n)] :
    IsComputablePartial ((finRep δ).prod (δ i)) (finRep δ)
      (fun xy ↦ .val (Function.update xy.1 i xy.2)) := by
  let idxMap : ℕ → ℕ := fun idx ↦
    if idx.unpair.1 < n then
      if idx.unpair.1 = i.val then 2 * idx.unpair.2 + 1
      else 2 * idx
    else 0
  let step : List ℕ → ℕ → Option ℕ := fun w idx ↦
    if idx.unpair.1 < n then w[idxMap idx]? else some 0
  have hidx_comp : Computable idxMap := by
    have hlt : ComputablePred fun idx : ℕ ↦ idx.unpair.1 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const n))
    have heq : ComputablePred fun idx : ℕ ↦ idx.unpair.1 = i.val :=
      Computable.computablePred
        (Primrec.eq.decide.to_comp.comp (Computable.fst.comp Computable.unpair)
          (Computable.const i.val))
    exact computable_ite hlt
      (computable_ite heq
        (Computable.succ.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Computable.snd.comp Computable.unpair)))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id))
      (Computable.const 0)
  have hcomp : Computable₂ step := by
    have hlt : ComputablePred fun p : List ℕ × ℕ ↦ p.2.unpair.1 < n :=
      Computable.computablePred
        (Primrec.nat_lt.decide.to_comp.comp
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)) (Computable.const n))
    exact (computable_ite hlt
      (Computable.list_getElem?.comp Computable.fst (hidx_comp.comp Computable.snd))
      (Computable.const (some 0))).to₂
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv idx b hb ↦ by
    dsimp only [step] at hb ⊢
    split_ifs at hb ⊢
    · exact isPrefixConsistent_iff.mp (isPrefixConsistent_getElem?_comp idxMap) huv hb
    · exact hb
  refine ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr
      ⟨_, computable_wordMachineOfStep hcomp, hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    fun p xy z hxy hz ↦ ?_⟩
  cases hz
  rcases xy with ⟨x, v⟩
  obtain ⟨hx, hv⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq, mem_finRep_iff] at hx
  rw [← sndStream_eq_oddSubseq] at hv
  let out : ℕ → ℕ := fun idx ↦ if idx.unpair.1 < n then p (idxMap idx) else 0
  refine ⟨out, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun idx ↦ ?_,
    mem_finRep_iff.mpr ⟨fun j ↦ ?_, fun k hk m ↦ ?_⟩⟩
  · refine ⟨idxMap idx + 1, ?_⟩
    dsimp only [step, out]
    split_ifs
    · simp
    · rfl
  · by_cases hji : j = i
    · subst hji
      have heq : untupleStream out j.val = sndStream p := by
        ext m; simp [out, idxMap, j.isLt, sndStream_apply]
      rw [heq, Function.update_self]; exact hv
    · have hjv : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      have heq : untupleStream out j.val = untupleStream (fstStream p) j.val := by
        ext m; simp [out, idxMap, j.isLt, hjv, fstStream_apply]
      rw [heq, Function.update_of_ne hji]; exact hx.1 j
  · simp [out, not_lt.mpr hk]

theorem realInvFlat_def (x : ℝ) : realInvFlat x = if x = 0 then .bot else .val x⁻¹ := rfl

end Papers.arxiv_1608_05787
