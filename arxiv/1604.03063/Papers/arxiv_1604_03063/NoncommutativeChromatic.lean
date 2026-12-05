module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Generalized Whitney
   formulas for broken circuits in ambigraphs and matroids", arXiv:1604.03063v3,
   https://arxiv.org/abs/1604.03063v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_1604_03063.Ambigraphs
public import Papers.arxiv_1604_03063.WeightedChromaticSymmetric

/-!
# Noncommutative Chromatic Symmetric Functions of Ambigraphs

This module formalizes Section 6.3 of Darij Grinberg, *Generalized Whitney formulas for broken
circuits in ambigraphs and matroids* (`arXiv:1604.03063v3`), under standard Lean axioms:

- the ring `NCPowerSeries k` ($\mathbf{k}\langle\langle X_1, X_2, \ldots \rangle\rangle$) of
  noncommutative formal power series over a commutative ring `k`, its subalgebra
  `ncSymmetricFunctions k` ($\Lambda_{\mathrm{NC}}$) of symmetric bounded-degree series, and the
  abelianization algebra homomorphism `ncAbelianize k` to `MvPowerSeries ℕ+ k` (Remark 6.19);
- the set-partition / equivalence-relation correspondence (Definition 6.20, Theorem 6.21) bridged
  to Mathlib's `Setoid.IsPartition` and `Setoid.Partitions`;
- noncommutative power-sum symmetric functions `ncPowerSum k P` ($P_{\mathbf{P}}$, Definition 6.23),
  the graph-list equivalence relation and set partition `graphListSetoid` / `graphListSetPartition`
  (Proposition 6.25, Definition 6.26);
- the noncommutative chromatic symmetric function `ncAmbiChromSym k G t` ($Y_{G,\mathbf{t}}$,
  Definition 6.17), the monochromatic-set-partition summation identity `lem_ncEqs_sum` (Lemma 6.32),
  and the generalized broken-circuit formulas `thm_ncambichromsym_varis` (Theorem 6.29),
  `cor_ncambichromsym_K_free` (Corollary 6.30), `cor_ncambichromsym_NBC` (Corollary 6.31), and
  `thm_ncambichromsym_empty` (Theorem 6.28).

## Source correspondence

In `chromatic.tex` (Section 6.3):

- Definition 6.17 (`def.ncambichromsym`, `chromatic.tex:9754–9778`): `ncColoringMonomial`,
  `ncAmbiChromSym`.
- Remark 6.19 (`rmk.ncambichromsym.lift`, `chromatic.tex:9800–9828`): `ncAbelianize`,
  `ncAbelianize_ncColoringMonomial`, `ncAbelianize_ncAmbiChromSym`.
- Definition 6.20 (`chromatic.tex:9843–9851`): `isPartition_iff_disjoint_nonempty_sUnion`.
- Theorem 6.21 (`thm.setpar.eqrel`, `chromatic.tex:9882–9923`): `thm_setpar_eqrel_a`,
  `setoidOfPartition`, `thm_setpar_eqrel_b`, `setoidEquivPartitions`, `thm_setpar_eqrel_c`.
- Definition 6.23 (`chromatic.tex:9951–9973`): `ncPowerSum`, `ncPowerSum_mem_ncSymmetricFunctions`.
- Proposition 6.25 (`prop.graph-setpar`, `chromatic.tex:10051–10063`): `graphListRel`,
  `prop_graph_setpar`.
- Definition 6.26 (`def.graph-setpar`, `chromatic.tex:10148–10169`): `graphListSetoid`,
  `graphListSetPartition`.
- Theorem 6.28 (`thm.ncambichromsym.empty`, `chromatic.tex:10207–10221`):
  `thm_ncambichromsym_empty`.
- Theorem 6.29 (`thm.ncambichromsym.varis`, `chromatic.tex:10223–10238`):
  `thm_ncambichromsym_varis`.
- Corollary 6.30 (`cor.ncambichromsym.K-free`, `chromatic.tex:10240–10253`):
  `cor_ncambichromsym_K_free`.
- Corollary 6.31 (`cor.ncambichromsym.NBC`, `chromatic.tex:10255–10268`):
  `cor_ncambichromsym_NBC`.
- Lemma 6.32 (`lem.ncEqs.sum`, `chromatic.tex:10279–10288`): `lem_ncEqs_sum`.
-/

public section

open Set

namespace Papers.arxiv_1604_03063

/-! ### 1. Noncommutative Formal Power Series `k⟪X₁, X₂, …⟫` and `Λ_NC` -/

/-- Noncommutative formal power series in countably many indeterminates `X₁, X₂, …` over `k`,
represented by coefficients on words `w : List ℕ+`. -/
@[ext]
structure NCPowerSeries (k : Type*) where
  /-- The coefficient of a noncommutative word `w : List ℕ+`. -/
  coeff : List ℕ+ → k

namespace NCPowerSeries

section AddCommGroup

instance {k : Type*} [Zero k] : Zero (NCPowerSeries k) := ⟨⟨fun _ ↦ 0⟩⟩
instance {k : Type*} [Add k] : Add (NCPowerSeries k) :=
  ⟨fun f g ↦ ⟨fun w ↦ f.coeff w + g.coeff w⟩⟩
instance {k : Type*} [Neg k] : Neg (NCPowerSeries k) := ⟨fun f ↦ ⟨fun w ↦ -f.coeff w⟩⟩
instance {k : Type*} [Sub k] : Sub (NCPowerSeries k) :=
  ⟨fun f g ↦ ⟨fun w ↦ f.coeff w - g.coeff w⟩⟩

@[simp] theorem zero_coeff {k : Type*} [Zero k] (w : List ℕ+) :
    (0 : NCPowerSeries k).coeff w = 0 := by rfl
@[simp] theorem add_coeff {k : Type*} [Add k] (f g : NCPowerSeries k) (w : List ℕ+) :
    (f + g).coeff w = f.coeff w + g.coeff w := by rfl
@[simp] theorem neg_coeff {k : Type*} [Neg k] (f : NCPowerSeries k) (w : List ℕ+) :
    (-f).coeff w = -f.coeff w := by rfl
@[simp] theorem sub_coeff {k : Type*} [Sub k] (f g : NCPowerSeries k) (w : List ℕ+) :
    (f - g).coeff w = f.coeff w - g.coeff w := by rfl

variable {k : Type*} [AddCommGroup k]

instance : AddCommGroup (NCPowerSeries k) where
  add_assoc f g h := by ext w; exact add_assoc (f.coeff w) (g.coeff w) (h.coeff w)
  zero_add f := by ext w; exact zero_add (f.coeff w)
  add_zero f := by ext w; exact add_zero (f.coeff w)
  nsmul n f := ⟨fun w ↦ n • f.coeff w⟩
  nsmul_zero f := by ext w; exact zero_nsmul (f.coeff w)
  nsmul_succ n f := by ext w; exact succ_nsmul (f.coeff w) n
  zsmul n f := ⟨fun w ↦ n • f.coeff w⟩
  zsmul_zero' f := by ext w; exact SubNegMonoid.zsmul_zero' (f.coeff w)
  zsmul_succ' n f := by ext w; exact SubNegMonoid.zsmul_succ' n (f.coeff w)
  zsmul_neg' n f := by ext w; exact SubNegMonoid.zsmul_neg' n (f.coeff w)
  neg_add_cancel f := by ext w; exact neg_add_cancel (f.coeff w)
  add_comm f g := by ext w; exact add_comm (f.coeff w) (g.coeff w)
  sub_eq_add_neg f g := by ext w; exact sub_eq_add_neg (f.coeff w) (g.coeff w)

/-- Evaluation at a word `w` as an additive monoid homomorphism. -/
def coeffAddMonoidHom (w : List ℕ+) : NCPowerSeries k →+ k where
  toFun f := f.coeff w
  map_zero' := by rfl
  map_add' _ _ := by rfl

@[simp]
theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → NCPowerSeries k) (w : List ℕ+) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  exact map_sum (coeffAddMonoidHom (k := k) w) f s

end AddCommGroup

section Ring

variable {k : Type*} [CommRing k]

instance : SMul k (NCPowerSeries k) := ⟨fun r f ↦ ⟨fun w ↦ r • f.coeff w⟩⟩

@[simp] theorem smul_coeff (r : k) (f : NCPowerSeries k) (w : List ℕ+) :
    (r • f).coeff w = r * f.coeff w := by
  change r • f.coeff w = r * f.coeff w
  exact smul_eq_mul r (f.coeff w)

instance : Module k (NCPowerSeries k) where
  one_smul f := by ext w; exact one_smul k (f.coeff w)
  mul_smul r s f := by ext w; exact mul_smul r s (f.coeff w)
  smul_zero r := by ext w; exact smul_zero r
  smul_add r f g := by ext w; exact smul_add r (f.coeff w) (g.coeff w)
  add_smul r s f := by ext w; exact add_smul r s (f.coeff w)
  zero_smul f := by ext w; exact zero_smul k (f.coeff w)

instance : One (NCPowerSeries k) := ⟨⟨fun w ↦ if w = [] then 1 else 0⟩⟩

instance : Mul (NCPowerSeries k) :=
  ⟨fun f g ↦ ⟨fun w ↦ ∑ i : Fin (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i)⟩⟩

@[simp] theorem one_coeff (w : List ℕ+) :
    (1 : NCPowerSeries k).coeff w = if w = [] then 1 else 0 := by rfl

theorem mul_coeff (f g : NCPowerSeries k) (w : List ℕ+) :
    (f * g).coeff w =
      ∑ i : Fin (w.length + 1), f.coeff (w.take i) * g.coeff (w.drop i) := by rfl

private theorem mul_assoc_coeff (f g h : NCPowerSeries k) (w : List ℕ+) :
    ((f * g) * h).coeff w = (f * (g * h)).coeff w := by
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  have hL := Fintype.sum_sigma
    (fun p : Σ j : Fin (w.length + 1), Fin ((w.take j.1).length + 1) ↦
      f.coeff ((w.take p.1.1).take p.2.1) * g.coeff ((w.take p.1.1).drop p.2.1) *
        h.coeff (w.drop p.1.1))
  have hR := Fintype.sum_sigma
    (fun p : Σ i : Fin (w.length + 1), Fin ((w.drop i.1).length + 1) ↦
      f.coeff (w.take p.1.1) *
        (g.coeff ((w.drop p.1.1).take p.2.1) * h.coeff ((w.drop p.1.1).drop p.2.1)))
  rw [← hL, ← hR]
  let e : (Σ j : Fin (w.length + 1), Fin ((w.take j.1).length + 1)) ≃
      (Σ i : Fin (w.length + 1), Fin ((w.drop i.1).length + 1)) :=
    { toFun := fun ⟨j, i⟩ ↦
        have hlen : (w.take j.1).length = j.1 := List.length_take_of_le (by omega)
        have hij : i.1 ≤ j.1 := by omega
        have hdlen : (w.drop i.1).length = w.length - i.1 := List.length_drop
        ⟨⟨i.1, by omega⟩, ⟨j.1 - i.1, by dsimp; omega⟩⟩
      invFun := fun ⟨i, m⟩ ↦
        have hdlen : (w.drop i.1).length = w.length - i.1 := List.length_drop
        have hsum : i.1 + m.1 ≤ w.length := by omega
        have htlen : (w.take (i.1 + m.1)).length = i.1 + m.1 := List.length_take_of_le hsum
        ⟨⟨i.1 + m.1, by omega⟩, ⟨i.1, by dsimp; omega⟩⟩
      left_inv := fun ⟨j, i⟩ ↦ by
        have hlen : (w.take j.1).length = j.1 := List.length_take_of_le (by omega)
        have hij : i.1 ≤ j.1 := by omega
        refine Sigma.ext (Fin.ext (by dsimp; omega)) ?_
        refine (Fin.heq_ext_iff ?_).mpr (by dsimp)
        dsimp
        rw [Nat.add_sub_cancel' hij]
      right_inv := fun ⟨i, m⟩ ↦ by
        refine Sigma.ext (Fin.ext rfl) ?_
        exact (Fin.heq_ext_iff rfl).mpr (by dsimp; omega) }
  refine Fintype.sum_equiv e _ _ fun ⟨j, i⟩ ↦ ?_
  have hlen : (w.take j.1).length = j.1 := List.length_take_of_le (by omega)
  have hij : i.1 ≤ j.1 := by omega
  have he1 : (e ⟨j, i⟩).1.1 = i.1 := rfl
  have he2 : (e ⟨j, i⟩).2.1 = j.1 - i.1 := rfl
  rw [he2, he1, List.take_take, Nat.min_eq_left hij, List.drop_take, List.drop_drop,
    Nat.add_sub_cancel' hij, mul_assoc]

instance : Ring (NCPowerSeries k) where
  mul_assoc f g h := by ext w; exact mul_assoc_coeff f g h w
  one_mul f := by
    ext w
    rw [mul_coeff, Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp
    · intro i _ hi
      have hne : w.take i.1 ≠ [] := by
        intro hnil
        have hlen : (w.take i.1).length = i.1 := List.length_take_of_le (by omega)
        rw [hnil, List.length_nil] at hlen
        exact hi (Fin.ext hlen.symm)
      simp [hne]
    · simp
  mul_one f := by
    ext w
    rw [mul_coeff, Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
    · simp
    · intro i _ hi
      have hne : w.drop i.1 ≠ [] := by
        intro hnil
        have hlen : (w.drop i.1).length = w.length - i.1 := List.length_drop
        rw [hnil, List.length_nil] at hlen
        have hi_le : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
        exact hi (Fin.ext (by dsimp; omega))
      simp [hne]
    · simp
  left_distrib f g h := by
    ext w
    simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext w
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul f := by ext w; simp [mul_coeff]
  mul_zero f := by ext w; simp [mul_coeff]

variable (k) in
/-- Embedding of scalars `k →+* NCPowerSeries k`. -/
def C : k →+* NCPowerSeries k where
  toFun r := ⟨fun w ↦ if w = [] then r else 0⟩
  map_one' := by rfl
  map_mul' r s := by
    ext w
    rw [mul_coeff]
    change (if w = [] then r * s else 0) = _
    by_cases hw : w = []
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (if w.take i.1 = [] then r else 0) * (if w.drop i.1 = [] then s else 0) = 0
      by_cases h1 : w.take i.1 = []
      · have h2 : w.drop i.1 ≠ [] := by
          intro h2
          have := List.take_append_drop i.1 w
          rw [h1, h2] at this
          exact hw this.symm
        simp [h1, h2]
      · simp [h1]
  map_zero' := by ext w; change (if w = [] then (0 : k) else 0) = 0; simp
  map_add' r s := by
    ext w
    change (if w = [] then r + s else 0) = (if w = [] then r else 0) + (if w = [] then s else 0)
    by_cases hw : w = [] <;> simp [hw]

@[simp]
theorem C_coeff (r : k) (w : List ℕ+) : (C k r).coeff w = if w = [] then r else 0 := by rfl

instance : Algebra k (NCPowerSeries k) where
  algebraMap := C k
  commutes' r f := by
    ext w
    rw [mul_coeff, mul_coeff]
    have hL :
        (∑ i : Fin (w.length + 1), (C k r).coeff (w.take i) * f.coeff (w.drop i)) =
          r * f.coeff w := by
      rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
      · simp
      · intro i _ hi
        have hne : w.take i.1 ≠ [] := by
          intro hnil
          have hlen : (w.take i.1).length = i.1 := List.length_take_of_le (by omega)
          rw [hnil, List.length_nil] at hlen
          exact hi (Fin.ext hlen.symm)
        simp [hne]
      · simp
    have hR :
        (∑ i : Fin (w.length + 1), f.coeff (w.take i) * (C k r).coeff (w.drop i)) =
          f.coeff w * r := by
      rw [Finset.sum_eq_single ⟨w.length, Nat.lt_succ_self _⟩]
      · simp
      · intro i _ hi
        have hne : w.drop i.1 ≠ [] := by
          intro hnil
          have hlen : (w.drop i.1).length = w.length - i.1 := List.length_drop
          rw [hnil, List.length_nil] at hlen
          have hi_le : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
          exact hi (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp
    rw [hL, hR, mul_comm]
  smul_def' r f := by
    ext w
    rw [smul_coeff, mul_coeff, Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp
    · intro i _ hi
      have hne : w.take i.1 ≠ [] := by
        intro hnil
        have hlen : (w.take i.1).length = i.1 := List.length_take_of_le (by omega)
        rw [hnil, List.length_nil] at hlen
        exact hi (Fin.ext hlen.symm)
      simp [hne]
    · simp

@[simp]
theorem algebraMap_coeff (r : k) (w : List ℕ+) :
    (algebraMap k (NCPowerSeries k) r).coeff w = if w = [] then r else 0 := by rfl

end Ring

end NCPowerSeries

/-- The `i`-th noncommuting indeterminate `Xᵢ ∈ NCPowerSeries k`. -/
def ncX (k : Type*) [CommRing k] (i : ℕ+) : NCPowerSeries k :=
  ⟨fun w ↦ if w = [i] then 1 else 0⟩

/-- The noncommutative monomial `X_{w₁} ⋯ X_{wₙ} ∈ NCPowerSeries k` attached to a word `w`. -/
def ncMonomial (k : Type*) [CommRing k] (w : List ℕ+) : NCPowerSeries k :=
  ⟨fun w' ↦ if w' = w then 1 else 0⟩

@[simp]
theorem ncMonomial_coeff (k : Type*) [CommRing k] (w w' : List ℕ+) :
    (ncMonomial k w).coeff w' = if w' = w then 1 else 0 := by rfl

@[simp]
theorem ncMonomial_nil (k : Type*) [CommRing k] : ncMonomial k [] = 1 := by rfl

@[simp]
theorem ncMonomial_singleton (k : Type*) [CommRing k] (i : ℕ+) :
    ncMonomial k [i] = ncX k i := by rfl

/-- Concatenating words corresponds to multiplying noncommutative monomials. -/
theorem ncMonomial_append (k : Type*) [CommRing k] (u v : List ℕ+) :
    ncMonomial k (u ++ v) = ncMonomial k u * ncMonomial k v := by
  ext w
  rw [ncMonomial_coeff, NCPowerSeries.mul_coeff]
  by_cases hw : w = u ++ v
  · subst hw
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨u.length, by simp⟩]
    · simp
    · intro i _ hi
      have hne : (u ++ v).take i.1 ≠ u := by
        intro heq
        have hlen := congrArg List.length heq
        have hle : i.1 ≤ (u ++ v).length := by omega
        rw [List.length_take_of_le hle] at hlen
        exact hi (Fin.ext hlen)
      simp [hne]
    · simp
  · simp only [hw, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : w.take i.1 = u
    · have h2 : w.drop i.1 ≠ v := by
        intro h2
        have := List.take_append_drop i.1 w
        rw [h1, h2] at this
        exact hw this.symm
      simp [h1, h2]
    · simp [h1]

/-- Every noncommutative monomial `ncMonomial k w` equals the ordered list product of `ncX k`. -/
theorem ncMonomial_eq_listProd (k : Type*) [CommRing k] (w : List ℕ+) :
    ncMonomial k w = (w.map (ncX k)).prod := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← ncMonomial_singleton, ← ncMonomial_append]
    rfl

/-! ### 2. Coefficientwise-Finite Infinite Sums in `NCPowerSeries k` -/

/-- A family of noncommutative power series is coefficientwise finite if every word appears with
nonzero coefficient in only finitely many terms. -/
def IsNCCoeffFinite {ι k : Type*} [Zero k] (F : ι → NCPowerSeries k) : Prop :=
  ∀ w : List ℕ+, ({ i : ι | (F i).coeff w ≠ 0 }).Finite

/-- Coefficientwise formal sum of a family of noncommutative power series. -/
noncomputable def ncFormalSum {ι k : Type*} [AddCommMonoid k] (F : ι → NCPowerSeries k) :
    NCPowerSeries k :=
  ⟨fun w ↦ ∑ᶠ i : ι, (F i).coeff w⟩

@[simp]
theorem coeff_ncFormalSum {ι k : Type*} [AddCommMonoid k] (F : ι → NCPowerSeries k)
    (w : List ℕ+) : (ncFormalSum F).coeff w = ∑ᶠ i : ι, (F i).coeff w := by rfl

theorem ncFormalSum_congr {ι k : Type*} [AddCommMonoid k] {F G : ι → NCPowerSeries k}
    (h : ∀ i, F i = G i) : ncFormalSum F = ncFormalSum G := by
  ext w
  exact finsum_congr fun i ↦ by rw [h i]

theorem ncFormalSum_subtype_ite {ι k : Type*} [AddCommGroup k] (p : ι → Prop) [DecidablePred p]
    (F : ι → NCPowerSeries k) :
    ncFormalSum (fun i : { i : ι // p i } ↦ F i.1) =
      ncFormalSum (fun i : ι ↦ if p i then F i else 0) := by
  ext w
  rw [coeff_ncFormalSum, coeff_ncFormalSum,
    finsum_subtype_eq_finsum_cond (p := p) (f := fun i ↦ (F i).coeff w)]
  refine finsum_congr fun i ↦ ?_
  rw [finsum_eq_if]
  split_ifs <;> rfl

theorem isNCCoeffFinite_subtype_ite {ι k : Type*} [Zero k] (p : ι → Prop) [DecidablePred p]
    {F : ι → NCPowerSeries k} (hF : IsNCCoeffFinite F) :
    IsNCCoeffFinite (fun i : ι ↦ if p i then F i else 0) := by
  intro w
  refine (hF w).subset fun i hi ↦ ?_
  by_cases hp : p i
  · simpa [hp] using hi
  · simp [hp] at hi

theorem isNCCoeffFinite_smul {ι k : Type*} [CommRing k] {F : ι → NCPowerSeries k}
    (hF : IsNCCoeffFinite F) (c : k) :
    IsNCCoeffFinite (fun i : ι ↦ c • F i) := by
  intro w
  refine (hF w).subset fun i hi ↦ ?_
  intro h0
  apply hi
  simp [h0]

theorem ncFormalSum_smul_left {ι k : Type*} [CommRing k] (c : k) (F : ι → NCPowerSeries k)
    (hF : IsNCCoeffFinite F) :
    ncFormalSum (fun i ↦ c • F i) = c • ncFormalSum F := by
  ext w
  rw [coeff_ncFormalSum, NCPowerSeries.smul_coeff, coeff_ncFormalSum]
  change (∑ᶠ i : ι, (AddMonoidHom.mulLeft c) ((F i).coeff w)) =
    (AddMonoidHom.mulLeft c) (∑ᶠ i : ι, (F i).coeff w)
  exact (AddMonoidHom.map_finsum (AddMonoidHom.mulLeft c) (hF w)).symm

private theorem finsum_finset_sum_comm {α ι k : Type*} [AddCommMonoid k]
    (s : Finset α) (g : α → ι → k) (hg : ∀ a ∈ s, (Function.support (g a)).Finite) :
    (∑ a ∈ s, ∑ᶠ i : ι, g a i) = ∑ᶠ i : ι, ∑ a ∈ s, g a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))]
    have hfin_s : (Function.support (fun i : ι ↦ ∑ b ∈ s, g b i)).Finite := by
      refine (s.finite_toSet.biUnion fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)).subset ?_
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      obtain ⟨b, hbs, hgb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      exact Set.mem_iUnion₂.mpr ⟨b, hbs, hgb⟩
    rw [← finsum_add_distrib (hg a (Finset.mem_insert_self a s)) hfin_s]
    refine finsum_congr fun i ↦ ?_
    rw [Finset.sum_insert ha]

theorem ncFormalSum_finsum_comm {α ι k : Type*} [Finite α] [AddCommGroup k]
    (F : α → ι → NCPowerSeries k) (hF : ∀ a, IsNCCoeffFinite (F a)) :
    (∑ᶠ a : α, ncFormalSum (F a)) = ncFormalSum (fun i ↦ ∑ᶠ a : α, F a i) := by
  let _ : Fintype α := Fintype.ofFinite α
  ext w
  rw [finsum_eq_sum_of_fintype, NCPowerSeries.sum_coeff, coeff_ncFormalSum]
  have h1 : ∀ a : α, (ncFormalSum (F a)).coeff w = ∑ᶠ i : ι, (F a i).coeff w := fun _ ↦ rfl
  simp_rw [h1]
  rw [finsum_finset_sum_comm Finset.univ (fun a i ↦ (F a i).coeff w) (fun a _ ↦ hF a w)]
  refine finsum_congr fun i ↦ ?_
  rw [finsum_eq_sum_of_fintype, NCPowerSeries.sum_coeff]

theorem ncFormalSum_equiv {α β k : Type*} [AddCommMonoid k] (e : α ≃ β)
    (F : α → NCPowerSeries k) (G : β → NCPowerSeries k) (h : ∀ a, F a = G (e a)) :
    ncFormalSum F = ncFormalSum G := by
  ext w
  rw [coeff_ncFormalSum, coeff_ncFormalSum]
  exact finsum_eq_of_bijective e e.bijective fun a ↦ by rw [h a]

/-! ### 3. The Subalgebra `Λ_NC` of Symmetric Bounded-Degree Noncommutative Series -/

/-- A noncommutative power series has bounded degree if all words above some length `N` have
coefficient `0`. -/
def IsNCBoundedDegree {k : Type*} [Zero k] (f : NCPowerSeries k) : Prop :=
  ∃ N : ℕ, ∀ w : List ℕ+, N < w.length → f.coeff w = 0

/-- A noncommutative power series is symmetric if it is invariant under all permutations of `ℕ+`. -/
def IsNCSymmetric {k : Type*} (f : NCPowerSeries k) : Prop :=
  ∀ (σ : Equiv.Perm ℕ+) (w : List ℕ+), f.coeff (w.map σ) = f.coeff w

/-- The `k`-subalgebra `Λ_NC` of symmetric bounded-degree noncommutative formal power series. -/
def ncSymmetricFunctions (k : Type*) [CommRing k] : Subalgebra k (NCPowerSeries k) where
  carrier := { f | IsNCBoundedDegree f ∧ IsNCSymmetric f }
  mul_mem' := by
    rintro f g ⟨⟨Nf, hNf⟩, hsf⟩ ⟨⟨Ng, hNg⟩, hsg⟩
    refine ⟨⟨Nf + Ng, fun w hw ↦ ?_⟩, fun σ w ↦ ?_⟩
    · rw [NCPowerSeries.mul_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : Nf < i.1
      · have hlen : (w.take i.1).length = i.1 := List.length_take_of_le (by omega)
        rw [hNf (w.take i.1) (by omega), zero_mul]
      · have hlen : (w.drop i.1).length = w.length - i.1 := List.length_drop
        rw [hNg (w.drop i.1) (by omega), mul_zero]
    · rw [NCPowerSeries.mul_coeff, NCPowerSeries.mul_coeff]
      let e : Fin ((w.map σ).length + 1) ≃ Fin (w.length + 1) :=
        finCongr (by rw [List.length_map])
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      have htake : (w.map σ).take i.1 = (w.take i.1).map σ := (List.map_take).symm
      have hdrop : (w.map σ).drop i.1 = (w.drop i.1).map σ := (List.map_drop).symm
      have hval : (e i).1 = i.1 := rfl
      rw [htake, hdrop, hsf, hsg, hval]
  one_mem' := ⟨⟨0, fun w hw ↦ by
    have hne : w ≠ [] := by intro h0; simp [h0] at hw
    simp [hne]⟩, fun σ w ↦ by
    by_cases hw : w = []
    · subst hw; simp
    · simp [hw]⟩
  add_mem' := by
    rintro f g ⟨⟨Nf, hNf⟩, hsf⟩ ⟨⟨Ng, hNg⟩, hsg⟩
    refine ⟨⟨max Nf Ng, fun w hw ↦ ?_⟩, fun σ w ↦ ?_⟩
    · simp [hNf w (lt_of_le_of_lt (le_max_left _ _) hw),
        hNg w (lt_of_le_of_lt (le_max_right _ _) hw)]
    · simp [hsf σ w, hsg σ w]
  zero_mem' := ⟨⟨0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  algebraMap_mem' r := ⟨⟨0, fun w hw ↦ by
    have hne : w ≠ [] := by intro h0; simp [h0] at hw
    simp [hne]⟩, fun σ w ↦ by
    by_cases hw : w = []
    · subst hw; simp
    · simp [hw]⟩

/-! ### 4. Set Partitions and Equivalence Relations (Definition 6.20, Theorem 6.21) -/

/-- Definition 6.20 characterization of a set partition: `Setoid.IsPartition P` holds if and only
if the blocks of `P` are pairwise disjoint, nonempty, and cover `Set.univ`. -/
theorem isPartition_iff_disjoint_nonempty_sUnion {α : Type*} (P : Set (Set α)) :
    Setoid.IsPartition P ↔
      P.PairwiseDisjoint id ∧ (∀ S ∈ P, S.Nonempty) ∧ ⋃₀ P = Set.univ := by
  constructor
  · intro hP
    exact ⟨hP.pairwiseDisjoint, fun _ hS ↦ Setoid.nonempty_of_mem_partition hP hS,
      hP.sUnion_eq_univ⟩
  · rintro ⟨hdisj, hne, hunion⟩
    refine hdisj.isPartition_of_exists_of_ne_empty (fun a ↦ ?_) (fun h0 ↦ ?_)
    · have ha : a ∈ ⋃₀ P := by rw [hunion]; trivial
      exact Set.mem_sUnion.mp ha
    · exact (hne ∅ h0).ne_empty rfl

/-- Theorem 6.21 (a) (`thm.setpar.eqrel`): the set of equivalence classes of any equivalence
relation on `α` is a set partition of `α`. -/
theorem thm_setpar_eqrel_a {α : Type*} (r : Setoid α) : Setoid.IsPartition r.classes :=
  Setoid.isPartition_classes r

/-- The equivalence relation `∼_P` attached to a set partition `P` (Theorem 6.21 (b)): `a ∼_P b`
iff `a` and `b` lie in the same block of `P`. -/
def setoidOfPartition {α : Type*} (P : Setoid.Partitions α) : Setoid α :=
  Setoid.mkClasses P.1 P.2.2

/-- Explicit block-membership characterization of `setoidOfPartition P` (Theorem 6.21 (b)). -/
theorem thm_setpar_eqrel_b {α : Type*} (P : Setoid.Partitions α) (a b : α) :
    setoidOfPartition P a b ↔ ∃ S ∈ P.1, a ∈ S ∧ b ∈ S := by
  constructor
  · intro hab
    obtain ⟨S, ⟨hSP, haS⟩, _⟩ := P.2.2 a
    exact ⟨S, hSP, haS, hab S hSP haS⟩
  · rintro ⟨S, hSP, haS, hbS⟩ T hTP haT
    have hST : S = T := Setoid.eq_of_mem_eqv_class P.2.2 hSP haS hTP haT
    rwa [← hST]

/-- Mutual-inverse bijection between equivalence relations on `α` and set partitions of `α`
(Theorem 6.21 (c)). -/
def setoidEquivPartitions (α : Type*) : Setoid α ≃ Setoid.Partitions α where
  toFun r := ⟨r.classes, Setoid.isPartition_classes r⟩
  invFun P := setoidOfPartition P
  left_inv r := Setoid.mkClasses_classes r
  right_inv P := Subtype.ext (Setoid.classes_mkClasses P.1 P.2)

/-- Explicit mutual-inverse identities for Theorem 6.21 (c) (`thm.setpar.eqrel`). -/
theorem thm_setpar_eqrel_c (α : Type*) :
    Function.LeftInverse (setoidOfPartition (α := α))
        (fun r : Setoid α ↦ (⟨r.classes, Setoid.isPartition_classes r⟩ : Setoid.Partitions α)) ∧
      Function.RightInverse (setoidOfPartition (α := α))
        (fun r : Setoid α ↦ (⟨r.classes, Setoid.isPartition_classes r⟩ : Setoid.Partitions α)) :=
  ⟨(setoidEquivPartitions α).left_inv, (setoidEquivPartitions α).right_inv⟩

/-! ### 5. Noncommutative Power-Sum Symmetric Functions and Graph-List Set Partitions -/

/-- Noncommutative power-sum symmetric function `P_𝐏 ∈ NCPowerSeries k` attached to a set partition
`P` of `Fin N` (Definition 6.23):
$$P_{\mathbf{P}} = \sum_{\substack{(i_1, \ldots, i_N) \in \mathbb{N}_+^N \\
  i_a = i_b \text{ whenever } a \sim_{\mathbf{P}} b}} X_{i_1} \cdots X_{i_N}.$$ -/
noncomputable def ncPowerSum (k : Type*) [CommRing k] {N : ℕ} (P : Setoid.Partitions (Fin N)) :
    NCPowerSeries k :=
  ncFormalSum (fun i : { i : Fin N → ℕ+ // ∀ a b : Fin N, setoidOfPartition P a b → i a = i b } ↦
    ncMonomial k (List.ofFn i.1))

/-- Unfolding lemma for `ncPowerSum`. -/
theorem ncPowerSum_def (k : Type*) [CommRing k] {N : ℕ} (P : Setoid.Partitions (Fin N)) :
    ncPowerSum k P =
      ncFormalSum
        (fun i : { i : Fin N → ℕ+ // ∀ a b : Fin N, setoidOfPartition P a b → i a = i b } ↦
        ncMonomial k (List.ofFn i.1)) := by
  rfl

/-- Coefficient of a `P`-compatible word of length `N` in `ncPowerSum k P` equals `1`. -/
theorem coeff_ncPowerSum_of_compat (k : Type*) [CommRing k] {N : ℕ}
    (P : Setoid.Partitions (Fin N)) {w : List ℕ+} (hlen : w.length = N)
    (hcompat : ∀ (a b : Fin N), setoidOfPartition P a b → w[a.1]? = w[b.1]?) :
    (ncPowerSum k P).coeff w = 1 := by
  classical
  rw [ncPowerSum_def, coeff_ncFormalSum]
  let i₀ : { i : Fin N → ℕ+ // ∀ a b : Fin N, setoidOfPartition P a b → i a = i b } :=
    ⟨fun a ↦ w[a.1]'(by omega), fun a b hab ↦ by
      have hq := hcompat a b hab
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hq
      exact hq⟩
  have hofFn : List.ofFn i₀.1 = w := by
    refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
    simp [i₀]
  rw [finsum_eq_single (f := fun i : { i : Fin N → ℕ+ //
      ∀ a b : Fin N, setoidOfPartition P a b → i a = i b } ↦
    (ncMonomial k (List.ofFn i.1)).coeff w) i₀]
  · simp [hofFn]
  · intro i hi
    have hne : w ≠ List.ofFn i.1 := by
      intro heq
      apply hi
      apply Subtype.ext
      funext a
      have := congrArg (fun l : List ℕ+ ↦ l[a.1]?) heq
      simp only [List.getElem?_eq_getElem (by omega : a.1 < w.length),
        List.getElem?_ofFn, a.2, ↓reduceDIte, Option.some.injEq] at this
      exact this.symm
    simp [hne]

/-- Coefficient of any non-`P`-compatible word in `ncPowerSum k P` equals `0`. -/
theorem coeff_ncPowerSum_of_not_compat (k : Type*) [CommRing k] {N : ℕ}
    (P : Setoid.Partitions (Fin N)) {w : List ℕ+}
    (h : ¬ (w.length = N ∧ ∀ (a b : Fin N), setoidOfPartition P a b → w[a.1]? = w[b.1]?)) :
    (ncPowerSum k P).coeff w = 0 := by
  rw [ncPowerSum_def, coeff_ncFormalSum]
  refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  have hne : w ≠ List.ofFn i.1 := by
    intro heq
    apply h
    refine ⟨by rw [heq, List.length_ofFn], fun a b hab ↦ ?_⟩
    subst heq
    simp only [List.getElem?_ofFn, a.2, b.2, ↓reduceDIte, Option.some.injEq]
    exact i.2 a b hab
  simp [hne]

/-- Every noncommutative power-sum series `ncPowerSum k P` belongs to `Λ_NC`. -/
theorem ncPowerSum_mem_ncSymmetricFunctions (k : Type*) [CommRing k] {N : ℕ}
    (P : Setoid.Partitions (Fin N)) :
    ncPowerSum k P ∈ ncSymmetricFunctions k := by
  classical
  refine ⟨⟨N, fun w hw ↦ coeff_ncPowerSum_of_not_compat k P fun h ↦ by omega⟩, fun σ w ↦ ?_⟩
  have hiff :
      ((w.map σ).length = N ∧
          ∀ (a b : Fin N), setoidOfPartition P a b → (w.map σ)[a.1]? = (w.map σ)[b.1]?) ↔
        (w.length = N ∧ ∀ (a b : Fin N), setoidOfPartition P a b → w[a.1]? = w[b.1]?) := by
    rw [List.length_map]
    refine and_congr_right fun hlen ↦ forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    simp [σ.injective.eq_iff]
  by_cases h : w.length = N ∧ ∀ (a b : Fin N), setoidOfPartition P a b → w[a.1]? = w[b.1]?
  · have h1 := hiff.mpr h
    rw [coeff_ncPowerSum_of_compat k P h1.1 h1.2, coeff_ncPowerSum_of_compat k P h.1 h.2]
  · rw [coeff_ncPowerSum_of_not_compat k P (fun h1 ↦ h (hiff.mp h1)),
      coeff_ncPowerSum_of_not_compat k P h]

/-- The index relation `i ≈ j ↔ t[i] ∼_{(V,B)} t[j]` on `Fin t.length` (Proposition 6.25). -/
def graphListRel {V : Type*} (G : SimpleGraph V) (t : List V) (i j : Fin t.length) : Prop :=
  G.Reachable t[i] t[j]

/-- Proposition 6.25 (`prop.graph-setpar`): the relation `graphListRel G t` is an equivalence
relation on `Fin t.length`. -/
theorem prop_graph_setpar {V : Type*} (G : SimpleGraph V) (t : List V) :
    Equivalence (graphListRel G t) where
  refl _ := SimpleGraph.Reachable.refl _
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- Definition 6.26 (a): the equivalence relation `≈_{(V,B,t)}` as a `Setoid (Fin t.length)`. -/
def graphListSetoid {V : Type*} (G : SimpleGraph V) (t : List V) : Setoid (Fin t.length) where
  r := graphListRel G t
  iseqv := prop_graph_setpar G t

/-- Definition 6.26 (b): the set partition `𝐏(V, B, t)` of `Fin t.length` induced by
`graphListSetoid`. -/
def graphListSetPartition {V : Type*} (G : SimpleGraph V) (t : List V) :
    Setoid.Partitions (Fin t.length) :=
  setoidEquivPartitions (Fin t.length) (graphListSetoid G t)

@[simp]
theorem setoidOfPartition_graphListSetPartition {V : Type*} (G : SimpleGraph V) (t : List V) :
    setoidOfPartition (graphListSetPartition G t) = graphListSetoid G t :=
  (setoidEquivPartitions (Fin t.length)).left_inv (graphListSetoid G t)

/-! ### 6. Noncommutative Chromatic Symmetric Function and Generalized Whitney Formulas -/

/-- The noncommutative coloring monomial `𝐗_{f,t} = X_{f(t₁)} ⋯ X_{f(t_N)}`
(Definition 6.17 (a)). -/
def ncColoringMonomial (k : Type*) [CommRing k] {V : Type*} (f : V → ℕ+) (t : List V) :
    NCPowerSeries k :=
  ncMonomial k (t.map f)

theorem ncColoringMonomial_eq_listProd (k : Type*) [CommRing k] {V : Type*} (f : V → ℕ+)
    (t : List V) :
    ncColoringMonomial k f t = (t.map (fun v ↦ ncX k (f v))).prod := by
  rw [ncColoringMonomial, ncMonomial_eq_listProd, List.map_map]
  rfl

/-- If every vertex of `V` appears at least once in `t`, the map `f ↦ t.map f` is injective, so the
family `f ↦ ncColoringMonomial k f t` is coefficientwise finite (cf. Remark 6.18). -/
theorem isNCCoeffFinite_ncColoringMonomial (k : Type*) [CommRing k] {V : Type*} (t : List V)
    (ht : ∀ v : V, v ∈ t) :
    IsNCCoeffFinite (fun f : V → ℕ+ ↦ ncColoringMonomial k f t) := by
  intro w
  refine Set.Subsingleton.finite ?_
  intro f₁ hf₁ f₂ hf₂
  have h1 : w = t.map f₁ := by
    by_contra hne
    exact hf₁ (by simp [ncColoringMonomial, hne])
  have h2 : w = t.map f₂ := by
    by_contra hne
    exact hf₂ (by simp [ncColoringMonomial, hne])
  have hmap : t.map f₁ = t.map f₂ := h1.symm.trans h2
  funext v
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (ht v)
  have hget := congrArg (fun l : List ℕ+ ↦ l[j]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
    Option.some.injEq, hjv] at hget
  exact hget

/-- The noncommutative chromatic symmetric function `Y_{G,t} ∈ NCPowerSeries k` of a finite
ambigraph `G` and vertex list `t` (Definition 6.17 (b)). -/
noncomputable def ncAmbiChromSym (k : Type*) [CommRing k] {V E : Type*} (G : Ambigraph V E)
    (t : List V) : NCPowerSeries k :=
  ncFormalSum (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦ ncColoringMonomial k f.1 t)

/-- Unfolding lemma for `ncAmbiChromSym`. -/
theorem ncAmbiChromSym_def (k : Type*) [CommRing k] {V E : Type*} (G : Ambigraph V E)
    (t : List V) :
    ncAmbiChromSym k G t =
      ncFormalSum
        (fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦ ncColoringMonomial k f.1 t) := by
  rfl

/-- Lemma 6.32 (`lem.ncEqs.sum`): summing `𝐗_{f,t}` over all colorings `f : V → ℕ+` with
`B ⊆ eqs f` yields the noncommutative power sum `P_{𝐏(V, B, t)}`. -/
theorem lem_ncEqs_sum (k : Type*) [CommRing k] {V : Type*} {B : Set (Sym2 V)}
    (hB : B ⊆ offDiagSym2 V) (t : List V) (ht : ∀ v : V, v ∈ t) :
    ncFormalSum (fun f : { f : V → ℕ+ // B ⊆ eqs f } ↦ ncColoringMonomial k f.1 t) =
      ncPowerSum k (graphListSetPartition (SimpleGraph.fromEdgeSet B) t) := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet B
  let P := graphListSetPartition H t
  have hrel : ∀ a b : Fin t.length, setoidOfPartition P a b ↔ H.Reachable t[a] t[b] := fun a b ↦ by
    rw [setoidOfPartition_graphListSetPartition]
    rfl
  have hconst : ∀ (f : V → ℕ+), B ⊆ eqs f → ∀ u v : V, H.Reachable u v → f u = f v := by
    intro f hf u v huv
    obtain ⟨w⟩ := huv
    induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hedge : s(x, y) ∈ B := by
        simpa [H, SimpleGraph.fromEdgeSet_adj] using hxy.1
      exact (s_mem_eqs_iff.mp (hf hedge)).2.trans ih
  let idxOf : V → Fin t.length := fun v ↦
    let h := List.getElem_of_mem (ht v)
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hidxOf : ∀ v : V, t[(idxOf v).1] = v := fun v ↦
    (Classical.choose_spec (List.getElem_of_mem (ht v))).2
  let Ψ : { f : V → ℕ+ // B ⊆ eqs f } ≃
      { i : Fin t.length → ℕ+ // ∀ a b : Fin t.length, setoidOfPartition P a b → i a = i b } :=
    { toFun := fun f ↦
        ⟨fun j ↦ f.1 t[j], fun a b hab ↦ hconst f.1 f.2 t[a] t[b] ((hrel a b).mp hab)⟩
      invFun := fun i ↦
        ⟨fun v ↦ i.1 (idxOf v), fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            have hne : u ≠ v := s_mem_offDiagSym2_iff.mp (hB he)
            have hadj : H.Adj u v := by
              simp [H, SimpleGraph.fromEdgeSet_adj, he, hne]
            have hreach : H.Reachable t[idxOf u] t[idxOf v] := by
              change H.Reachable t[(idxOf u).1] t[(idxOf v).1]
              rw [hidxOf u, hidxOf v]
              exact hadj.reachable
            exact s_mem_eqs_iff.mpr ⟨hne, i.2 (idxOf u) (idxOf v) ((hrel _ _).mpr hreach)⟩⟩
      left_inv := fun f ↦ by
        apply Subtype.ext
        funext v
        dsimp
        rw [hidxOf v]
      right_inv := fun i ↦ by
        apply Subtype.ext
        funext j
        dsimp
        have hreach : H.Reachable t[idxOf t[j]] t[j] := by
          change H.Reachable t[(idxOf t[j]).1] t[j.1]
          rw [hidxOf t[j]]
          exact SimpleGraph.Reachable.refl _
        exact i.2 (idxOf t[j]) j ((hrel _ _).mpr hreach) }
  rw [ncPowerSum_def]
  refine ncFormalSum_equiv Ψ _ _ fun f ↦ ?_
  dsimp only [Ψ, ncColoringMonomial]
  congr 1
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp

/-- Theorem 6.29 (`thm.ncambichromsym.varis`): generalized weighted broken-circuit formula for the
noncommutative chromatic symmetric function `Y_{G,t}` of a finite ambigraph `G`. -/
theorem thm_ncambichromsym_varis {V E X k : Type*} [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) (a : 𝔉 → k) :
    ncAmbiChromSym k G t =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ((∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1) •
            ncPowerSum k (graphListSetPartition (G.unionGraph F) t)) := by
  classical
  let w : Set E → k := fun F ↦
    (-1 : k) ^ F.ncard * ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ F }, a K.1
  have hstep1 : ∀ f : V → ℕ+,
      (if G.IsProperColoring f then ncColoringMonomial k f t else 0) =
        ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then w F • ncColoringMonomial k f t else 0 := by
    intro f
    have hprop : (if G.IsProperColoring f then ncColoringMonomial k f t else 0) =
        ((iverson (G.eqsSet f = ∅) : ℤ) : k) • ncColoringMonomial k f t := by
      rw [lem_ambiEqs_proper, intCast_iverson]
      split_ifs <;> simp
    rw [hprop, ← lem_ambiNBCm_moeb G ℓ h𝔉 a f]
    have hreidx :
        (∑ᶠ B : { B : Set E // B ⊆ G.eqsSet f },
          (-1 : k) ^ (B : Set E).ncard *
            ∏ᶠ K : { K : 𝔉 // (K : Set E) ⊆ (B : Set E) }, a K.1) =
          ∑ᶠ F : Set E, if F ⊆ G.eqsSet f then w F else 0 := by
      rw [finsum_subtype_eq_finsum_cond (p := fun F : Set E ↦ F ⊆ G.eqsSet f) (f := w)]
      exact finsum_congr fun F ↦ finsum_eq_if
    rw [hreidx]
    let _ : Fintype (Set E) := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    split_ifs <;> simp
  have hcf : ∀ F : Set E,
      IsNCCoeffFinite
        (fun f : V → ℕ+ ↦ if F ⊆ G.eqsSet f then w F • ncColoringMonomial k f t else 0) :=
    fun F ↦ isNCCoeffFinite_subtype_ite (fun f : V → ℕ+ ↦ F ⊆ G.eqsSet f)
      (isNCCoeffFinite_smul (isNCCoeffFinite_ncColoringMonomial k t ht) (w F))
  rw [ncAmbiChromSym_def,
    ncFormalSum_subtype_ite G.IsProperColoring (fun f ↦ ncColoringMonomial k f t),
    ncFormalSum_congr hstep1, ← ncFormalSum_finsum_comm _ hcf]
  refine finsum_congr fun F ↦ ?_
  have hcongr_ite :
      (fun f : V → ℕ+ ↦ if F ⊆ G.eqsSet f then w F • ncColoringMonomial k f t else 0) =
        (fun f : V → ℕ+ ↦
          if G.unionEdges F ⊆ eqs f then w F • ncColoringMonomial k f t else 0) := by
    funext f
    simp [lem_ambiEqs_union G f F]
  rw [hcongr_ite, ← ncFormalSum_subtype_ite (fun f : V → ℕ+ ↦ G.unionEdges F ⊆ eqs f)
    (fun f ↦ w F • ncColoringMonomial k f t)]
  have hcf_sub : IsNCCoeffFinite
      (fun f : { f : V → ℕ+ // G.unionEdges F ⊆ eqs f } ↦ ncColoringMonomial k f.1 t) := by
    intro m
    exact ((isNCCoeffFinite_ncColoringMonomial k t ht m).preimage Subtype.val_injective.injOn)
  rw [ncFormalSum_smul_left (w F) _ hcf_sub,
    lem_ncEqs_sum k (G.unionEdges_subset_offDiag F) t ht, mul_smul, ← Ambigraph.unionGraph_def]

/-- Corollary 6.30 (`cor.ncambichromsym.K-free`): `𝔉`-free expansion of `ncAmbiChromSym k G t`. -/
theorem cor_ncambichromsym_K_free {V E X k : Type*} [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) (ℓ : E → X) {𝔉 : Set (Set E)}
    (h𝔉 : ∀ K ∈ 𝔉, G.IsBrokenCircuit ℓ K) :
    ncAmbiChromSym k G t =
      ∑ᶠ F : { F : Set E // IsKFree 𝔉 F },
        (-1 : k) ^ (F : Set E).ncard •
          ncPowerSum k (graphListSetPartition (G.unionGraph F.1) t) := by
  classical
  rw [thm_ncambichromsym_varis G t ht ℓ h𝔉 (fun _ ↦ (0 : k))]
  let term : Set E → NCPowerSeries k := fun F ↦
    (-1 : k) ^ F.ncard • ncPowerSum k (graphListSetPartition (G.unionGraph F) t)
  have hzero : ∀ F : Set E,
      (-1 : k) ^ F.ncard •
          ((∏ᶠ _ : { K : 𝔉 // (K : Set E) ⊆ F }, (0 : k)) •
            ncPowerSum k (graphListSetPartition (G.unionGraph F) t)) =
        if IsKFree 𝔉 F then term F else 0 := by
    intro F
    rw [finprod_zero_eq_ite_isKFree_of_finite 𝔉 (Set.toFinite F)]
    split_ifs <;> simp [term]
  rw [finsum_congr hzero, finsum_subtype_eq_finsum_cond (p := IsKFree 𝔉) (f := term)]
  exact finsum_congr fun _ ↦ finsum_eq_if.symm

/-- Corollary 6.31 (`cor.ncambichromsym.NBC`): non-broken-circuit expansion of
`ncAmbiChromSym k G t`. -/
theorem cor_ncambichromsym_NBC {V E X k : Type*} [Finite E] [LinearOrder X] [CommRing k]
    (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) (ℓ : E → X) :
    ncAmbiChromSym k G t =
      ∑ᶠ F : { F : Set E // IsKFree { K | G.IsBrokenCircuit ℓ K } F },
        (-1 : k) ^ (F : Set E).ncard •
          ncPowerSum k (graphListSetPartition (G.unionGraph F.1) t) :=
  cor_ncambichromsym_K_free G t ht ℓ fun _ hK ↦ hK

/-- Theorem 6.28 (`thm.ncambichromsym.empty`): unfiltered subset expansion of
`ncAmbiChromSym k G t`. -/
theorem thm_ncambichromsym_empty {V E k : Type*} [Finite E] [CommRing k]
    (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) :
    ncAmbiChromSym k G t =
      ∑ᶠ F : Set E,
        (-1 : k) ^ F.ncard •
          ncPowerSum k (graphListSetPartition (G.unionGraph F) t) := by
  rw [thm_ncambichromsym_varis G t ht (fun _ : E ↦ (0 : ℕ)) (𝔉 := ∅) (fun _ h ↦ False.elim h)
    (fun x ↦ False.elim x.2)]
  refine finsum_congr fun F ↦ ?_
  have hempty : IsEmpty { K : (∅ : Set (Set E)) // (K : Set E) ⊆ F } := ⟨fun x ↦ x.1.2⟩
  rw [finprod_of_isEmpty, one_smul]

/-- For any finite ambigraph `G` and spanning vertex list `t`, `ncAmbiChromSym k G t` belongs to
the subalgebra `Λ_NC`. -/
theorem ncAmbiChromSym_mem_ncSymmetricFunctions {V E k : Type*} [Finite E] [CommRing k]
    (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) :
    ncAmbiChromSym k G t ∈ ncSymmetricFunctions k := by
  let _ : Fintype (Set E) := Fintype.ofFinite _
  rw [thm_ncambichromsym_empty G t ht, finsum_eq_sum_of_fintype]
  exact Subalgebra.sum_mem _ fun F _ ↦
    Subalgebra.smul_mem _ (ncPowerSum_mem_ncSymmetricFunctions k _) _

/-! ### 7. Abelianization Lift to Weighted Chromatic Symmetric Functions (Remark 6.19) -/

/-- The commutative exponent vector (`ℕ+ →₀ ℕ`) counting occurrences of each letter in a word
`w`. -/
noncomputable def wordToFinsupp (w : List ℕ+) : ℕ+ →₀ ℕ :=
  (w.map fun a ↦ Finsupp.single a 1).sum

@[simp]
theorem wordToFinsupp_nil : wordToFinsupp [] = 0 := by rfl

@[simp]
theorem wordToFinsupp_cons (a : ℕ+) (w : List ℕ+) :
    wordToFinsupp (a :: w) = Finsupp.single a 1 + wordToFinsupp w := by rfl

theorem wordToFinsupp_append (u v : List ℕ+) :
    wordToFinsupp (u ++ v) = wordToFinsupp u + wordToFinsupp v := by
  simp [wordToFinsupp, List.map_append, List.sum_append]

theorem wordToFinsupp_apply (w : List ℕ+) (a : ℕ+) : wordToFinsupp w a = w.count a := by
  induction w with
  | nil => simp [wordToFinsupp]
  | cons b t ih =>
    rw [wordToFinsupp_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases hba : b = a
    · subst hba; simp [add_comm]
    · simp [hba]

theorem length_eq_sum_wordToFinsupp (w : List ℕ+) :
    w.length = (wordToFinsupp w).sum (fun _ n ↦ n) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, wordToFinsupp_cons,
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih]
    omega

theorem mem_support_wordToFinsupp_iff (w : List ℕ+) (a : ℕ+) :
    a ∈ (wordToFinsupp w).support ↔ a ∈ w := by
  rw [Finsupp.mem_support_iff, wordToFinsupp_apply, ← Nat.pos_iff_ne_zero, List.count_pos_iff]

/-- Only finitely many words `w : List ℕ+` abelianize to a given exponent vector `m : ℕ+ →₀ ℕ`. -/
theorem finite_wordToFinsupp_eq (m : ℕ+ →₀ ℕ) :
    ({ w : List ℕ+ | wordToFinsupp w = m }).Finite := by
  let N := m.sum (fun _ n ↦ n)
  let φ : { w : List ℕ+ // wordToFinsupp w = m } → (Fin N → m.support) :=
    fun ⟨w, hw⟩ j ↦
      have hlen : w.length = N := by rw [length_eq_sum_wordToFinsupp, hw]
      ⟨w[j.1]'(by omega), by
        have hmem : w[j.1]'(by omega) ∈ (wordToFinsupp w).support :=
          (mem_support_wordToFinsupp_iff _ _).mpr (List.getElem_mem (by omega))
        exact hw ▸ hmem⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ h
    apply Subtype.ext
    have h1 : w₁.1.length = N := by rw [length_eq_sum_wordToFinsupp, w₁.2]
    have h2 : w₂.1.length = N := by rw [length_eq_sum_wordToFinsupp, w₂.2]
    refine List.ext_getElem (h1.trans h2.symm) fun j hj1 hj2 ↦ ?_
    have hj := congrArg (fun g : Fin N → m.support ↦ (g ⟨j, by omega⟩).1) h
    exact hj
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

/-- The abelianization map `π : k⟪X₁, X₂, …⟫ → k[[x₁, x₂, …]]` sending `Xᵢ ↦ xᵢ` (Remark 6.19). -/
noncomputable def ncAbelianizeFun (k : Type*) [CommRing k] (f : NCPowerSeries k) :
    MvPowerSeries ℕ+ k :=
  fun m ↦ ∑ᶠ w : { w : List ℕ+ // wordToFinsupp w = m }, f.coeff w.1

theorem coeff_ncAbelianizeFun (k : Type*) [CommRing k] (f : NCPowerSeries k) (m : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff m (ncAbelianizeFun k f) =
      ∑ᶠ w : { w : List ℕ+ // wordToFinsupp w = m }, f.coeff w.1 := by
  rfl

/-- The vertex weight function `w(v) = t.count v ∈ ℕ+` induced by a spanning vertex list `t`
(Remark 6.19). -/
def listWeight {V : Type*} [DecidableEq V] (t : List V) (ht : ∀ v : V, v ∈ t) (v : V) : ℕ+ :=
  ⟨t.count v, List.count_pos_iff.mpr (ht v)⟩

/-- Remark 6.19 (a): `π(𝐗_{f,t}) = 𝐱_{f,w}` where `w(v)` is the multiplicity of `v` in `t`. -/
theorem ncAbelianizeFun_ncColoringMonomial (k : Type*) [CommRing k] {V : Type*} [Finite V]
    [DecidableEq V] (t : List V) (ht : ∀ v : V, v ∈ t) (f : V → ℕ+) :
    ncAbelianizeFun k (ncColoringMonomial k f t) =
      weightedColoringMonomial k (listWeight t ht) f := by
  let _ : Fintype V := Fintype.ofFinite V
  have hcount : ∀ (l : List V) (a : ℕ+),
      (l.map f).count a = ∑ v : V, if f v = a then l.count v else 0 := by
    intro l a
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.count_cons, ih]
      simp_rw [List.count_cons]
      have hsplit :
          (∑ v : V, if f v = a then xs.count v + (if x == v then 1 else 0) else 0) =
            (∑ v : V, if f v = a then xs.count v else 0) +
              ∑ v : V, if f v = a then (if x == v then 1 else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> simp
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp [beq_iff_eq]
      · intro v _ hvx
        simp [beq_iff_eq, Ne.symm hvx]
      · simp
  have hwt : wordToFinsupp (t.map f) = ∑ v : V, Finsupp.single (f v) (listWeight t ht v : ℕ) := by
    ext a
    rw [wordToFinsupp_apply, Finset.sum_apply', hcount t a]
    simp only [Finsupp.single_apply, listWeight, PNat.mk_coe]
  have hmon :
      weightedColoringMonomial k (listWeight t ht) f =
        MvPowerSeries.monomial (wordToFinsupp (t.map f)) 1 := by
    rw [weightedColoringMonomial_eq_monomial, hwt, finsum_eq_sum_of_fintype]
  rw [hmon]
  ext m
  rw [coeff_ncAbelianizeFun, MvPowerSeries.coeff_monomial]
  by_cases hm : m = wordToFinsupp (t.map f)
  · simp only [hm, ↓reduceIte]
    rw [finsum_eq_single (f := fun u : { w : List ℕ+ // wordToFinsupp w = m } ↦
      (ncColoringMonomial k f t).coeff u.1) ⟨t.map f, hm.symm⟩]
    · simp [ncColoringMonomial]
    · intro u hu
      have hne : u.1 ≠ t.map f := fun heq ↦ hu (Subtype.ext heq)
      simp only [ncColoringMonomial, ncMonomial_coeff, hne, ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    refine finsum_eq_zero_of_forall_eq_zero fun u ↦ ?_
    have hne : u.1 ≠ t.map f := fun heq ↦ hm (by rw [← u.2, heq])
    simp only [ncColoringMonomial, ncMonomial_coeff, hne, ↓reduceIte]

/-- Remark 6.19 (b): `π(Y_{G,t}) = X_{G,w}` where `w(v)` is the multiplicity of `v` in `t`. -/
theorem ncAbelianizeFun_ncAmbiChromSym (k : Type*) [CommRing k] {V E : Type*} [Finite V]
    [DecidableEq V] (G : Ambigraph V E) (t : List V) (ht : ∀ v : V, v ∈ t) :
    ncAbelianizeFun k (ncAmbiChromSym k G t) =
      weightedAmbiChromSym k G (listWeight t ht) := by
  classical
  ext m
  rw [coeff_ncAbelianizeFun, weightedAmbiChromSym_def, coeff_formalSum]
  have hfinW : Finite { w : List ℕ+ // wordToFinsupp w = m } :=
    Set.finite_coe_iff.mp (finite_wordToFinsupp_eq m)
  let _ : Fintype { w : List ℕ+ // wordToFinsupp w = m } := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hcf_f : ∀ w : { w : List ℕ+ // wordToFinsupp w = m },
      (Function.support fun f : { f : V → ℕ+ // G.IsProperColoring f } ↦
        (ncColoringMonomial k f.1 t).coeff w.1).Finite := fun w ↦
    (isNCCoeffFinite_ncColoringMonomial k t ht w.1).preimage Subtype.val_injective.injOn
  have hlhs :
      (∑ w : { w : List ℕ+ // wordToFinsupp w = m }, (ncAmbiChromSym k G t).coeff w.1) =
        ∑ᶠ f : { f : V → ℕ+ // G.IsProperColoring f },
          ∑ w : { w : List ℕ+ // wordToFinsupp w = m }, (ncColoringMonomial k f.1 t).coeff w.1 := by
    change (∑ w : { w : List ℕ+ // wordToFinsupp w = m },
      ∑ᶠ f : { f : V → ℕ+ // G.IsProperColoring f }, (ncColoringMonomial k f.1 t).coeff w.1) = _
    exact finsum_finset_sum_comm Finset.univ
      (fun (w : { w : List ℕ+ // wordToFinsupp w = m })
        (f : { f : V → ℕ+ // G.IsProperColoring f }) ↦ (ncColoringMonomial k f.1 t).coeff w.1)
      (fun w _ ↦ hcf_f w)
  rw [hlhs]
  refine finsum_congr fun f ↦ ?_
  rw [← finsum_eq_sum_of_fintype, ← coeff_ncAbelianizeFun,
    ncAbelianizeFun_ncColoringMonomial k t ht f.1]

/-- Concrete non-vacuity and strict noncommutativity witness for Section 6.3: on `K₂` (two vertices
`0, 1` joined by one singleton edgery) with repeated vertex list `t = [0, 1, 0]`, the coefficient of
`X₁ X₂ X₁` in `Y_{G,t}` is `1` while the coefficient of `X₁ X₁ X₂` is `0`. -/
theorem ncAmbiChromSym_noncomm_witness :
    let G := Ambigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let t : List (Fin 2) := [0, 1, 0]
    (ncAmbiChromSym ℤ G t).coeff [1, 2, 1] = 1 ∧
      (ncAmbiChromSym ℤ G t).coeff [1, 1, 2] = 0 := by
  dsimp only
  let G := Ambigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  let t : List (Fin 2) := [0, 1, 0]
  have h12 : (ncAmbiChromSym ℤ G t).coeff [1, 2, 1] = 1 := by
    let f₀ : { f : Fin 2 → ℕ+ // G.IsProperColoring f } :=
      ⟨fun i ↦ if i = 0 then 1 else 2, Ambigraph.ofSimpleGraph_isProperColoring_iff.mpr
        (isProperColoring_iff.mpr fun u v huv ↦ by
          fin_cases u <;> fin_cases v <;> simp_all)⟩
    rw [ncAmbiChromSym_def, coeff_ncFormalSum,
      finsum_eq_single (f := fun f : { f : Fin 2 → ℕ+ // G.IsProperColoring f } ↦
        (ncColoringMonomial ℤ f.1 t).coeff [1, 2, 1]) f₀]
    · simp [ncColoringMonomial, f₀, t]
    · intro f hf
      have hne : ([1, 2, 1] : List ℕ+) ≠ t.map f.1 := by
        intro heq
        apply hf
        apply Subtype.ext
        funext i
        fin_cases i
        · have := congrArg (fun l : List ℕ+ ↦ l[0]?) heq
          simpa [t, f₀] using this.symm
        · have := congrArg (fun l : List ℕ+ ↦ l[1]?) heq
          simpa [t, f₀] using this.symm
      simp [ncColoringMonomial, hne]
  have h112 : (ncAmbiChromSym ℤ G t).coeff [1, 1, 2] = 0 := by
    rw [ncAmbiChromSym_def, coeff_ncFormalSum]
    refine finsum_eq_zero_of_forall_eq_zero fun f ↦ ?_
    have hne : ([1, 1, 2] : List ℕ+) ≠ t.map f.1 := by
      intro heq
      have h0 := congrArg (fun l : List ℕ+ ↦ l[0]?) heq
      have h2 := congrArg (fun l : List ℕ+ ↦ l[2]?) heq
      simp only [t, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq] at h0 h2
      have : (1 : ℕ+) = 2 := h0.trans h2.symm
      exact absurd this (by decide)
    simp [ncColoringMonomial, hne]
  exact ⟨h12, h112⟩

end Papers.arxiv_1604_03063
