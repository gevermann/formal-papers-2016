module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgis Petridis, "Pinned algebraic
   distances determined by Cartesian products in $\mathbb{F}_p^2$", arXiv:1610.03172v2,
   https://arxiv.org/abs/1610.03172v2. Original paper copyright (c) 2016 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1610_03172.PointPlaneReduction

import Mathlib.Algebra.Polynomial.Roots

/-!
# Collinearity Bound, Small-Set Claim, and Main Pinned Cartesian Distance Theorem

This module formalizes the Fourth–Sixth steps, the small-set `Claim`, and the main theorem
(Theorem 1.1) of Giorgis Petridis, *Pinned algebraic distances determined by Cartesian
products in $\mathbb{F}_p^2$* (`arXiv:1610.03172v2`, `Cart_Dist.tex`):

1. **Collinearity bound $k \le 2 |A|$** (`Cart_Dist.tex`, lines 263–267, Fourth step):
   - `Papers.arxiv_1610_03172.affineMaxCollinear_cartesianPointSet_le`: over any field $F$ of
     characteristic $\neq 2$, the maximum number of collinear points in `cartesianPointSet A` is
     at most $2 |A|$.
2. **Distance-energy upper bound, small-set `Claim`, and main theorem** (`Cart_Dist.tex`,
   lines 131–138, 221–233, 269–274):
   - `Papers.arxiv_1610_03172.exists_const_equidistantTripleCount_cartesian_le`: under
     $|A| \le C_0 p^{2/3}$, $N = O(|A|^{9/2})$.
   - `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_cartesian_ge_of_card_le` (`Claim`):
     under $|A| \le C_0 p^{2/3}$ and $A \neq \emptyset$, there exists $u \in A \times A$ with
     $|\Delta_u(A \times A)| = \Omega(|A|^{3/2})$.
   - `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_cartesian_ge` (Theorem 1.1):
     there exists an absolute constant $c > 0$ such that for every odd prime $p$ and every
     nonempty subset $A \subseteq \mathbb{F}_p$, there exist $a, b \in A$ with
     $|\Delta_{(a, b)}(A \times A)| \ge c \min\{p, |A|^{3/2}\}$, together with the equivalent
     $|E|^{3/4}$ form `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_product_ge`.
3. **Concrete $\mathbb{F}_3$ discrepancy counterexamples and $\mathbb{F}_5$ witness**:
   - `Papers.arxiv_1610_03172.coord_sign_zmod3_counterexample`: concrete $\mathbb{F}_3$
     counterexample for the intermediate sign discrepancy on lines 237, 239, 243, and 253.
   - `Papers.arxiv_1610_03172.card_cartesianPointSet_zmod3_counterexample`: concrete
     $\mathbb{F}_3$ counterexample for the line-259 polynomial $|P| = |A|^3 - 2|A|^2 + |A|$.
   - `Papers.arxiv_1610_03172.nondegenerate_witness_zmod5`: concrete non-degenerate witness on
     $\mathbb{F}_5$ inhabiting all theorem and claim hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_1610_03172.affineMaxCollinear_cartesianPointSet_le`: collinearity bound
  $\mathrm{affineMaxCollinear}\, P \le 2 |A|$.
- `Papers.arxiv_1610_03172.exists_const_equidistantTripleCount_cartesian_le`,
  `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_cartesian_ge_of_card_le`,
  `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_cartesian_ge`,
  `Papers.arxiv_1610_03172.exists_const_pinnedDistSet_product_ge`: $O(|A|^{9/2})$ distance
  energy bound, the $|A| = O(p^{2/3})$ `Claim`, and Theorem 1.1.
- `Papers.arxiv_1610_03172.coord_sign_zmod3_counterexample`,
  `Papers.arxiv_1610_03172.card_cartesianPointSet_zmod3_counterexample`,
  `Papers.arxiv_1610_03172.nondegenerate_witness_zmod5`: $\mathbb{F}_3$ discrepancy
  counterexamples and $\mathbb{F}_5$ non-degenerate witness.

## Source correspondence

- `Cart_Dist.tex` (`arXiv:1610.03172v2`):
  - Theorem 1.1 (Section 1, lines 131–138; Section 4, lines 221–233):
    `exists_const_pinnedDistSet_cartesian_ge`, `exists_const_pinnedDistSet_product_ge`.
  - `Claim` (Section 4, lines 226–228 & 271–274):
    `exists_const_pinnedDistSet_cartesian_ge_of_card_le`.
  - Fourth step (lines 263–267): `affineMaxCollinear_cartesianPointSet_le`.
  - Fifth step (line 269): `exists_const_equidistantTripleCount_cartesian_le`.

## Implementation notes

- Section 4, coordinate expansion and Second step (`Cart_Dist.tex`, lines 237–259): see
  `coord_sign_zmod3_counterexample`, `card_cartesianPointSet_zmod3_counterexample`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_1610_03172

open Finset PlanarDistance Polynomial
open scoped BigOperators Pointwise

/-! ### 1. Collinearity bound $\mathrm{affineMaxCollinear}\, P \le 2 |A|$ (Fourth step) -/

section CollinearityBound

/-- For any field $F$ of characteristic $\neq 2$ and any finite set $A \subseteq F$, the maximum
number of collinear points in `cartesianPointSet A` is at most $2 |A|$. -/
theorem affineMaxCollinear_cartesianPointSet_le {F : Type*} [Field F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    Projectivization.affineMaxCollinear (cartesianPointSet A) ≤ 2 * #A := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [Projectivization.affineMaxCollinear_le_iff]
  intro L hLP hLcol
  by_cases hL1 : #L ≤ 1
  · rcases Finset.eq_empty_or_nonempty A with rfl | hAne
    · have hP0 : cartesianPointSet (∅ : Finset F) = ∅ := by simp [cartesianPointSet_def]
      have hL0 : L = ∅ := Finset.subset_empty.mp (hP0 ▸ hLP)
      simp [hL0]
    · have hApos : 1 ≤ #A := hAne.card_pos
      omega
  · push Not at hL1
    obtain ⟨p₀, hp₀L, p₁, hp₁L, hp₀₁⟩ := Finset.one_lt_card.mp hL1
    obtain ⟨d, hd_mem⟩ :=
      (collinear_iff_of_mem (k := F) (p₀ := p₀) (Finset.mem_coe.mpr hp₀L)).mp hLcol
    obtain ⟨t₁, ht₁⟩ := hd_mem p₁ (Finset.mem_coe.mpr hp₁L)
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply hp₀₁
      simpa [hd0] using ht₁.symm
    by_cases hd1 : d.1 ≠ 0
    · -- Lines not contained in any `{X = const}` plane intersect each `{X = 2 u}` in at most one
      -- point, hence meet `P` in at most `|A| ≤ 2 |A|` points.
      have hcardA : #L ≤ #(A.image fun u : F ↦ 2 * u) := by
        refine Finset.card_le_card_of_injOn Prod.fst
          (fun p hp ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hfst ↦ ?_)
        · obtain ⟨u₁, hu₁, _, _, _, _, _, hmap⟩ := mem_cartesianPointSet_iff.mp (hLP hp)
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u₁, hu₁, congrArg Prod.fst hmap⟩)
        · obtain ⟨r₁, hr₁⟩ := hd_mem q₁ hq₁
          obtain ⟨r₂, hr₂⟩ := hd_mem q₂ hq₂
          have h1 : r₁ * d.1 + p₀.1 = r₂ * d.1 + p₀.1 := by
            have e₁ := congrArg Prod.fst hr₁
            have e₂ := congrArg Prod.fst hr₂
            simpa [vadd_eq_add] using e₁.symm.trans (hfst.trans e₂)
          have hr : r₁ = r₂ := mul_right_cancel₀ hd1 (add_right_cancel h1)
          rw [hr₁, hr₂, hr]
      calc
        #L ≤ #(A.image fun u : F ↦ 2 * u) := hcardA
        _ ≤ #A := Finset.card_image_le
        _ ≤ 2 * #A := Nat.le_mul_of_pos_left #A (by decide)
    · -- Lines contained in a plane `{X = 2 u₀}` satisfy `d.1 = 0`, `(d.2.1, d.2.2) ≠ (0, 0)`,
      -- hence satisfy the nontrivial linear relation `d.2.2 * y - d.2.1 * z = γ`. For each
      -- `v₂ ∈ A`, `w₂` is a root of a nonzero polynomial of degree `≤ 2`, giving `≤ 2` solutions.
      push Not at hd1
      have hd23 : d.2.1 ≠ 0 ∨ d.2.2 ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hd_ne (Prod.ext hd1 (Prod.ext h0.1 h0.2))
      obtain ⟨u₀, hu₀A, _, _, _, _, _, hp₀_eq⟩ := mem_cartesianPointSet_iff.mp (hLP hp₀L)
      have hp₀_fst : p₀.1 = 2 * u₀ := (congrArg Prod.fst hp₀_eq).symm
      set α : F := d.2.2
      set β : F := -d.2.1
      set γ : F := α * p₀.2.1 + β * p₀.2.2
      have hαβ_ne : α ≠ 0 ∨ β ≠ 0 := by
        rcases hd23 with h2 | h3
        · exact Or.inr (neg_ne_zero.mpr h2)
        · exact Or.inl h3
      have hline_eq : ∀ p ∈ L, p.1 = 2 * u₀ ∧ α * p.2.1 + β * p.2.2 = γ := by
        intro p hp
        obtain ⟨r, hr⟩ := hd_mem p (Finset.mem_coe.mpr hp)
        have hpx : p.1 = r * d.1 + p₀.1 := by simpa [vadd_eq_add] using congrArg Prod.fst hr
        have hpy : p.2.1 = r * d.2.1 + p₀.2.1 := by
          simpa [vadd_eq_add] using congrArg (fun x ↦ x.2.1) hr
        have hpz : p.2.2 = r * d.2.2 + p₀.2.2 := by
          simpa [vadd_eq_add] using congrArg (fun x ↦ x.2.2) hr
        refine ⟨by rw [hpx, hd1, mul_zero, zero_add, hp₀_fst], ?_⟩
        rw [hpy, hpz]
        dsimp [α, β, γ]
        ring
      let S : Finset (F × F) :=
        A.offDiag.filter fun vw ↦ cartesianPointMap (u₀, vw.1, vw.2) ∈ L
      have hL_eq_image : L = S.image (fun vw ↦ cartesianPointMap (u₀, vw.1, vw.2)) := by
        ext p
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_offDiag, Prod.exists]
        constructor
        · intro hp
          obtain ⟨u₁, -, v₂, hv₂, w₂, hw₂, hne, hmap⟩ := mem_cartesianPointSet_iff.mp (hLP hp)
          have hu₁₀ : u₁ = u₀ := by
            apply mul_left_cancel₀ htwo
            have hfst1 : 2 * u₁ = p.1 := congrArg Prod.fst hmap
            exact hfst1.trans (hline_eq p hp).1
          subst hu₁₀
          exact ⟨v₂, w₂, ⟨⟨hv₂, hw₂, hne⟩, hmap.symm ▸ hp⟩, hmap⟩
        · rintro ⟨v₂, w₂, ⟨-, hp⟩, rfl⟩
          exact hp
      have hL_card_S : #L = #S := by
        rw [hL_eq_image, Finset.card_image_of_injOn]
        intro ⟨v₁, w₁⟩ h₁ ⟨v₂, w₂⟩ h₂ hEq
        have hne₁ : v₁ ≠ w₁ := (Finset.mem_offDiag.mp (Finset.mem_filter.mp h₁).1).2.2
        have hne₂ : v₂ ≠ w₂ := (Finset.mem_offDiag.mp (Finset.mem_filter.mp h₂).1).2.2
        have hinj := injOn_cartesianPointMap hchar (show v₁ ≠ w₁ from hne₁)
          (show v₂ ≠ w₂ from hne₂) hEq
        exact (Prod.mk.inj hinj).2
      rw [hL_card_S]
      have hmaps : ∀ vw ∈ S, vw.1 ∈ A := fun vw hvw ↦
        (Finset.mem_offDiag.mp (Finset.mem_filter.mp hvw).1).1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc
        ∑ v₂ ∈ A, #(S.filter fun vw ↦ vw.1 = v₂)
          ≤ ∑ _v₂ ∈ A, 2 := Finset.sum_le_sum fun v₂ hv₂A ↦ ?_
        _ = 2 * #A := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      set c₀ : F := β * v₂ ^ 2 + α * v₂ - γ
      let Ppoly : F[X] := C (-β) * X ^ 2 + C (-α) * X ^ 1 + C c₀
      have hP_ne : Ppoly ≠ 0 := by
        intro h0
        rcases hαβ_ne with hα | hβ
        · apply hα
          have hc1 : Ppoly.coeff 1 = -α := by
            simp [Ppoly, coeff_C]
          have h01 : Ppoly.coeff 1 = 0 := by rw [h0, coeff_zero]
          exact neg_eq_zero.mp (hc1.symm.trans h01)
        · apply hβ
          have hc2 : Ppoly.coeff 2 = -β := by
            simp [Ppoly]
          have h02 : Ppoly.coeff 2 = 0 := by rw [h0, coeff_zero]
          exact neg_eq_zero.mp (hc2.symm.trans h02)
      have hP_deg : Ppoly.natDegree ≤ 2 := by
        refine (natDegree_add_le _ _).trans
          (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
        · exact natDegree_C_mul_X_pow_le (-β) 2
        · exact (natDegree_C_mul_X_pow_le (-α) 1).trans (by decide)
        · rw [natDegree_C]
          exact Nat.zero_le 2
      let R : Finset F := Ppoly.roots.toFinset
      have hR_card : #R ≤ 2 :=
        (Multiset.toFinset_card_le Ppoly.roots).trans ((card_roots' Ppoly).trans hP_deg)
      refine le_trans ?_ hR_card
      refine Finset.card_le_card_of_injOn Prod.snd
        (fun ⟨v', w₂⟩ hvw ↦ ?_)
        (fun ⟨v₁', w₁'⟩ h₁ ⟨v₂', w₂'⟩ h₂ hsnd ↦ ?_)
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hvw) with ⟨hvwS, hv'⟩
        have hv'_eq : v' = v₂ := hv'
        have hpL : cartesianPointMap (u₀, v₂, w₂) ∈ L := by
          have hpL' : cartesianPointMap (u₀, v', w₂) ∈ L := (Finset.mem_filter.mp hvwS).2
          rwa [hv'_eq] at hpL'
        have hrel := (hline_eq _ hpL).2
        simp only [cartesianPointMap_apply] at hrel
        have heval : Ppoly.eval w₂ = 0 := by
          simp only [Ppoly, c₀, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_one]
          linear_combination hrel
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((mem_roots hP_ne).mpr heval))
      · have hv₁ : v₁' = v₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hv₂ : v₂' = v₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        exact Prod.ext (hv₁.trans hv₂.symm) hsnd

end CollinearityBound

/-! ### 2. Distance-energy bound, small-set claim, and main theorem -/

section MainTheorem

/-- For every $C_0 \ge 0$, there exists an absolute constant $C > 0$ such that for every odd prime
$p$ and every finite subset $A \subseteq \mathbb{F}_p$ with $|A| \le C_0 p^{2/3}$, the
equidistant-triple count $N$ of $A \times A \subseteq \mathbb{F}_p^2$ satisfies
$N \le C |A|^{9/2}$. -/
theorem exists_const_equidistantTripleCount_cartesian_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ A : Finset (ZMod p), (#A : ℝ) ≤ C₀ * (p : ℝ) ^ (2 / 3 : ℝ) →
          (equidistantTripleCount (A ×ˢ A) : ℝ) ≤ C * (#A : ℝ) ^ (9 / 2 : ℝ) := by
  obtain ⟨C_rud, hC_rud_pos, hRud⟩ := exists_const_rudnev_point_plane_zmod (C₀ := C₀ ^ 3)
    (pow_nonneg hC₀ 3)
  refine ⟨3 * C_rud + 4, by positivity, fun p _ hp2 A hAcard ↦ ?_⟩
  rcases Finset.eq_empty_or_nonempty A with rfl | hAne
  · simp
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n p]
      exact hp2
    have h1_le_A : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hAne.card_pos
    have hA_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    set P := cartesianPointSet A
    set S := cartesianPlaneSet A
    have hPS : #P = #S := card_cartesianPointSet_eq_card_cartesianPlaneSet hchar A
    have hP_le_A3 : (#P : ℝ) ≤ (#A : ℝ) ^ 3 := by
      exact_mod_cast card_cartesianPointSet_le_cube hchar A
    have hA3_le : (#A : ℝ) ^ 3 ≤ C₀ ^ 3 * (p : ℝ) ^ 2 := by
      calc
        (#A : ℝ) ^ 3 ≤ (C₀ * (p : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hA_nn hAcard 3
        _ = C₀ ^ 3 * ((p : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by ring
        _ = C₀ ^ 3 * (p : ℝ) ^ 2 := by
          congr 1
          rw [← Real.rpow_natCast ((p : ℝ) ^ (2 / 3 : ℝ)) 3,
            ← Real.rpow_mul (Nat.cast_nonneg p),
            show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hP_cutoff : (#P : ℝ) ≤ C₀ ^ 3 * (p : ℝ) ^ 2 := hP_le_A3.trans hA3_le
    have hinc := hRud p hp2 P S (fun π hπ ↦ isHyperplane_mem_cartesianPlaneSet hπ) hPS hP_cutoff
    have hP32_le : (#P : ℝ) ^ (3 / 2 : ℝ) ≤ (#A : ℝ) ^ (9 / 2 : ℝ) := by
      calc
        (#P : ℝ) ^ (3 / 2 : ℝ) ≤ ((#A : ℝ) ^ 3) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hP_le_A3 (by norm_num)
        _ = (#A : ℝ) ^ (9 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (#A : ℝ) 3, ← Real.rpow_mul hA_nn]
          norm_num
    have hk_le : (Projectivization.affineMaxCollinear P : ℝ) ≤ 2 * (#A : ℝ) := by
      exact_mod_cast affineMaxCollinear_cartesianPointSet_le hchar A
    have hA4_le_A92 : (#A : ℝ) ^ 4 ≤ (#A : ℝ) ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (#A : ℝ) 4]
      exact Real.rpow_le_rpow_of_exponent_le h1_le_A (by norm_num)
    have hkP_le : (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ) ≤
        2 * (#A : ℝ) ^ (9 / 2 : ℝ) := by
      calc
        (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)
          ≤ (2 * (#A : ℝ)) * (#A : ℝ) ^ 3 :=
            mul_le_mul hk_le hP_le_A3 (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (#A : ℝ) ^ 4 := by ring
        _ ≤ 2 * (#A : ℝ) ^ (9 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hA4_le_A92 (by norm_num)
    have hN_decomp : (equidistantTripleCount (A ×ˢ A) : ℝ) ≤
        (affineSubspaceIncidences P S : ℝ) + 4 * (#A : ℝ) ^ 4 := by
      exact_mod_cast equidistantTripleCount_cartesian_le_add_incidences hchar A
    calc
      (equidistantTripleCount (A ×ˢ A) : ℝ)
        ≤ (affineSubspaceIncidences P S : ℝ) + 4 * (#A : ℝ) ^ 4 := hN_decomp
      _ ≤ C_rud * ((#P : ℝ) ^ (3 / 2 : ℝ) +
            (Projectivization.affineMaxCollinear P : ℝ) * (#P : ℝ)) +
            4 * (#A : ℝ) ^ 4 := add_le_add_left hinc _
      _ ≤ C_rud * ((#A : ℝ) ^ (9 / 2 : ℝ) + 2 * (#A : ℝ) ^ (9 / 2 : ℝ)) +
            4 * (#A : ℝ) ^ (9 / 2 : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP32_le hkP_le) hC_rud_pos.le)
            (mul_le_mul_of_nonneg_left hA4_le_A92 (by norm_num))
      _ = (3 * C_rud + 4) * (#A : ℝ) ^ (9 / 2 : ℝ) := by ring

/-- **Small-set pinned Cartesian distance bound**: for every $C_0 \ge 0$, there exists $c > 0$ such
that for every odd prime $p$ and every nonempty subset $A \subseteq \mathbb{F}_p$ satisfying
$|A| \le C_0 p^{2/3}$, there exists $u \in A \times A$ with
$|\Delta_u(A \times A)| \ge c |A|^{3/2}$. -/
theorem exists_const_pinnedDistSet_cartesian_ge_of_card_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ A : Finset (ZMod p), A.Nonempty → (#A : ℝ) ≤ C₀ * (p : ℝ) ^ (2 / 3 : ℝ) →
          ∃ u ∈ A ×ˢ A, c * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ #(pinnedDistSet u (A ×ˢ A)) := by
  obtain ⟨C, hCpos, hNbound⟩ := exists_const_equidistantTripleCount_cartesian_le hC₀
  refine ⟨C⁻¹, inv_pos.mpr hCpos, fun p _ hp2 A hAne hAcard ↦ ?_⟩
  have hEne : (A ×ˢ A).Nonempty := hAne.product hAne
  obtain ⟨u, huE, hu_ge⟩ := exists_mem_card_pinnedDistSet_ge hEne
  refine ⟨u, huE, ?_⟩
  have hApos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hAne.card_pos
  have hNpos : (0 : ℝ) < (equidistantTripleCount (A ×ˢ A) : ℝ) := by
    exact_mod_cast equidistantTripleCount_pos hEne
  have hNle : (equidistantTripleCount (A ×ˢ A) : ℝ) ≤ C * (#A : ℝ) ^ (9 / 2 : ℝ) :=
    hNbound p hp2 A hAcard
  have hEcard : (#(A ×ˢ A) : ℝ) ^ 3 = (#A : ℝ) ^ 6 := by
    rw [Finset.card_product]
    push_cast
    ring
  have hpow_split : (#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ) = (#A : ℝ) ^ 6 := by
    rw [← Real.rpow_add hApos, show (3 / 2 : ℝ) + (9 / 2 : ℝ) = (6 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hdiv : C⁻¹ * (#A : ℝ) ^ (3 / 2 : ℝ) ≤
      (#(A ×ˢ A) : ℝ) ^ 3 / (equidistantTripleCount (A ×ˢ A) : ℝ) := by
    rw [le_div_iff₀ hNpos, hEcard]
    calc
      C⁻¹ * (#A : ℝ) ^ (3 / 2 : ℝ) * (equidistantTripleCount (A ×ˢ A) : ℝ)
        ≤ C⁻¹ * (#A : ℝ) ^ (3 / 2 : ℝ) * (C * (#A : ℝ) ^ (9 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hNle (by positivity)
      _ = (C⁻¹ * C) * ((#A : ℝ) ^ (3 / 2 : ℝ) * (#A : ℝ) ^ (9 / 2 : ℝ)) := by ring
      _ = (#A : ℝ) ^ 6 := by rw [inv_mul_cancel₀ hCpos.ne', one_mul, hpow_split]
  exact hdiv.trans hu_ge

/-- **Petridis's pinned Cartesian algebraic distance theorem**: there exists an absolute constant
$c > 0$ such that for every odd prime $p$ and every nonempty subset $A \subseteq \mathbb{F}_p$,
there exist $a, b \in A$ such that
$|\Delta_{(a, b)}(A \times A)| \ge c \min\{p, |A|^{3/2}\}$. -/
theorem exists_const_pinnedDistSet_cartesian_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ A : Finset (ZMod p), A.Nonempty →
          ∃ a ∈ A, ∃ b ∈ A,
            c * min (p : ℝ) ((#A : ℝ) ^ (3 / 2 : ℝ)) ≤
              #(pinnedDistSet (a, b) (A ×ˢ A)) := by
  obtain ⟨c₁, hc₁pos, hClaim⟩ :=
    exists_const_pinnedDistSet_cartesian_ge_of_card_le (C₀ := 1) (by norm_num)
  refine ⟨c₁ / 4, by positivity, fun p _ hp2 A hAne ↦ ?_⟩
  by_cases hsmall : (#A : ℝ) ≤ 1 * (p : ℝ) ^ (2 / 3 : ℝ)
  · obtain ⟨⟨a, b⟩, hab, hge⟩ := hClaim p hp2 A hAne hsmall
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨a, ha, b, hb, ?_⟩
    calc
      (c₁ / 4) * min (p : ℝ) ((#A : ℝ) ^ (3 / 2 : ℝ))
        ≤ c₁ * min (p : ℝ) ((#A : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ c₁ * (#A : ℝ) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁pos.le
      _ ≤ #(pinnedDistSet (a, b) (A ×ˢ A)) := hge
  · -- Large-set regime `#A > p^(2/3)`: pass to a subset `A' ⊆ A` of cardinality `⌊p^(2/3)⌋₊`.
    push Not at hsmall
    rw [one_mul] at hsmall
    have hp_prime : p.Prime := Fact.out
    let m : ℕ := ⌊(p : ℝ) ^ (2 / 3 : ℝ)⌋₊
    have hm_ge1 : 1 ≤ m := Nat.le_floor <| by
      simpa using Real.one_le_rpow (by exact_mod_cast hp_prime.one_lt.le : (1 : ℝ) ≤ p)
        (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hm_le_rpow : (m : ℝ) ≤ 1 * (p : ℝ) ^ (2 / 3 : ℝ) := by
      rw [one_mul]
      exact Nat.floor_le (by positivity)
    have hm_le_A : m ≤ #A := by
      have hm_lt : (m : ℝ) < (#A : ℝ) := (Nat.floor_le (by positivity)).trans_lt hsmall
      exact_mod_cast hm_lt.le
    obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hm_le_A
    have hA'ne : A'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨a, b⟩, hab', hge'⟩ :=
      hClaim p hp2 A' hA'ne (by simpa only [hA'card] using hm_le_rpow)
    rcases Finset.mem_product.mp hab' with ⟨ha', hb'⟩
    have hmono : #(pinnedDistSet (a, b) (A' ×ˢ A')) ≤ #(pinnedDistSet (a, b) (A ×ˢ A)) :=
      Finset.card_le_card (pinnedDistSet_mono (a, b) (Finset.product_subset_product hA'sub hA'sub))
    have hp_le_2m : (p : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (m : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (2 / 3 : ℝ))
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith
    have hp_le_4m : (p : ℝ) ≤ 4 * (m : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hp_le_2m (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg p), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one, Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h1
      have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
          (by norm_num)
      exact h1.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
    refine ⟨a, hA'sub ha', b, hA'sub hb', ?_⟩
    rw [hA'card] at hge'
    calc
      (c₁ / 4) * min (p : ℝ) ((#A : ℝ) ^ (3 / 2 : ℝ))
        ≤ (c₁ / 4) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (c₁ / 4) * (4 * (m : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_le_4m (by positivity)
      _ = c₁ * (m : ℝ) ^ (3 / 2 : ℝ) := by ring
      _ ≤ #(pinnedDistSet (a, b) (A' ×ˢ A')) := hge'
      _ ≤ #(pinnedDistSet (a, b) (A ×ˢ A)) := by exact_mod_cast hmono

/-- Equivalent $|E|^{3/4}$ formulation on $E = A \times A$: there exists an absolute constant
$c > 0$ such that for every odd prime $p$ and every nonempty subset $A \subseteq \mathbb{F}_p$,
putting $E = A \times A$, there exists $u \in E$ with
$|\Delta_u(E)| \ge c \min\{p, |E|^{3/4}\}$. -/
theorem exists_const_pinnedDistSet_product_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ A : Finset (ZMod p), A.Nonempty →
          ∃ u ∈ A ×ˢ A,
            c * min (p : ℝ) ((#(A ×ˢ A) : ℝ) ^ (3 / 4 : ℝ)) ≤
              #(pinnedDistSet u (A ×ˢ A)) := by
  obtain ⟨c, hcpos, hMain⟩ := exists_const_pinnedDistSet_cartesian_ge
  refine ⟨c, hcpos, fun p _ hp2 A hAne ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hge⟩ := hMain p hp2 A hAne
  have hrpow : (#(A ×ˢ A) : ℝ) ^ (3 / 4 : ℝ) = (#A : ℝ) ^ (3 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have hsq : (#(A ×ˢ A) : ℝ) = (#A : ℝ) ^ (2 : ℕ) := by
      rw [Finset.card_product]
      push_cast
      ring
    rw [hsq, ← Real.rpow_natCast (#A : ℝ) 2, ← Real.rpow_mul hnn]
    norm_num
  exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, by rwa [hrpow]⟩

end MainTheorem

/-! ### 3. Concrete $\mathbb{F}_3$ discrepancy counterexamples and $\mathbb{F}_5$ witness -/

section Witnesses

/-- Concrete counterexample on $\mathbb{F}_3$ ($p = 3$ odd prime) to the $+ (v_2^2 - w_2^2)$ sign
in the intermediate coordinate expansion, the degenerate condition $2 u_2 = -v_2 - w_2$, and the
$+1$ third normal coordinate: for $u = (0, 1)$, $v = (0, 2)$, $w = (0, 0) \in \mathbb{F}_3^2$,
$\|u - v\| = \|u - w\| = 1$, $v_1 = w_1$, $v_2 \neq w_2$, and $2 u_2 = v_2 + w_2$, while the
plus-signed coordinate equation, $2 u_2 = -v_2 - w_2$, and the $+1$-normal dot product all fail. -/
theorem coord_sign_zmod3_counterexample :
    let u : ZMod 3 × ZMod 3 := (0, 1)
    let v : ZMod 3 × ZMod 3 := (0, 2)
    let w : ZMod 3 × ZMod 3 := (0, 0)
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧
      planarNormSq (u - v) = planarNormSq (u - w) ∧
      2 * u.1 * (v.1 - w.1) + 2 * u.2 * (v.2 - w.2) - (v.2 ^ 2 - w.2 ^ 2) = v.1 ^ 2 - w.1 ^ 2 ∧
      2 * u.1 * (v.1 - w.1) + 2 * u.2 * (v.2 - w.2) + (v.2 ^ 2 - w.2 ^ 2) ≠ v.1 ^ 2 - w.1 ^ 2 ∧
      v.2 ≠ w.2 ∧ 2 * u.2 = v.2 + w.2 ∧ 2 * u.2 ≠ -v.2 - w.2 ∧
      tripleDot (2 * u.1, v.2 - w.2, v.2 ^ 2 - w.2 ^ 2) (v.1 - w.1, 2 * u.2, 1) ≠
        v.1 ^ 2 - w.1 ^ 2 := by
  decide

/-- Concrete counterexample on $p = 3$ and $A = \{0, 1\} \subseteq \mathbb{F}_3$ (`#A = 2`) to the
polynomial identity $|P| = |\Pi| = |A|^3 - 2|A|^2 + |A|$: `cartesianPointSet A` and
`cartesianPlaneSet A` have exact cardinality $4 = |A|^3 - |A|^2$, whereas
$|A|^3 - 2|A|^2 + |A| = 2$ (and the unguarded set builder including $v_2 = w_2$ has cardinality
$6 = |A|^3 - |A|^2 + |A| \neq 2$). -/
theorem card_cartesianPointSet_zmod3_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let A : Finset (ZMod 3) := {0, 1}
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ A.Nonempty ∧ #A = 2 ∧
      #(cartesianPointSet A) = 4 ∧
      #(cartesianPlaneSet A) = 4 ∧
      #(cartesianPointSet A) ≠ #A ^ 3 - 2 * #A ^ 2 + #A ∧
      #((A ×ˢ A ×ˢ A).image cartesianPointMap) = 6 ∧
      #((A ×ˢ A ×ˢ A).image cartesianPointMap) ≠ #A ^ 3 - 2 * #A ^ 2 + #A := by
  let A : Finset (ZMod 3) := {0, 1}
  have h3prime : Nat.Prime 3 := by decide
  have h3ne2 : (3 : ℕ) ≠ 2 := by decide
  have hAne : A.Nonempty := ⟨0, by decide⟩
  have hAcard : #A = 2 := by decide
  have hfull : #((A ×ˢ A ×ˢ A).image cartesianPointMap) = 6 := by decide
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 3]
    decide
  have _ : Fact (Nat.Prime 3) := ⟨h3prime⟩
  have hPcard : #(cartesianPointSet A) = 4 := by
    rw [card_cartesianPointSet hchar A, hAcard]
    norm_num
  have hScard : #(cartesianPlaneSet A) = 4 := by
    rw [card_cartesianPlaneSet hchar A, hAcard]
    norm_num
  refine ⟨h3prime, h3ne2, hAne, hAcard, hPcard, hScard, ?_, hfull, ?_⟩
  · rw [hPcard, hAcard]
    norm_num
  · rw [hfull, hAcard]
    norm_num

/-- Concrete non-degenerate witness on the odd prime field $\mathbb{F}_5$ (`p = 5 ≠ 2`) and
$A = \{0, 1, 2\} \subseteq \mathbb{F}_5$ (`#A = 3 ≥ 2`), simultaneously inhabiting every hypothesis
of the main theorem, the small-set claim (with $C_0 = 2$), the Cauchy–Schwarz averaging lemma, and
Rudnev's point-plane incidence theorem: $|P| = |\Pi| = 18 > 0$, every element of $\Pi$ is an affine
hyperplane, $|A \times A| = 9$, and $\Delta_{(0, 0)}(A \times A) = \mathbb{F}_5$ achieves all $5$
field elements. -/
theorem nondegenerate_witness_zmod5 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let A : Finset (ZMod 5) := {0, 1, 2}
    Nat.Prime 5 ∧ (5 : ℕ) ≠ 2 ∧ A.Nonempty ∧ #A = 3 ∧
      (#A : ℝ) ≤ 2 * (5 : ℝ) ^ (2 / 3 : ℝ) ∧
      #(cartesianPointSet A) = 18 ∧
      #(cartesianPlaneSet A) = 18 ∧
      (∀ π ∈ cartesianPlaneSet A, IsAffineHyperplane π) ∧
      (#(cartesianPointSet A) : ℝ) ≤ (5 : ℝ) ^ 2 ∧
      #(pinnedDistSet (0, 0) (A ×ˢ A)) = 5 := by
  let A : Finset (ZMod 5) := {0, 1, 2}
  have h5prime : Nat.Prime 5 := by decide
  have h5ne2 : (5 : ℕ) ≠ 2 := by decide
  have hAne : A.Nonempty := ⟨0, by decide⟩
  have hAcard : #A = 3 := by decide
  have hpinned : #(pinnedDistSet (0, 0) (A ×ˢ A)) = 5 := by decide
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 5]
    decide
  have _ : Fact (Nat.Prime 5) := ⟨h5prime⟩
  have hPcard : #(cartesianPointSet A) = 18 := by
    rw [card_cartesianPointSet hchar A, hAcard]
    norm_num
  have hScard : #(cartesianPlaneSet A) = 18 := by
    rw [card_cartesianPlaneSet hchar A, hAcard]
    norm_num
  have hShyp : ∀ π ∈ cartesianPlaneSet A, IsAffineHyperplane π :=
    fun _ hπ ↦ isHyperplane_mem_cartesianPlaneSet hπ
  have hcutoff : (#A : ℝ) ≤ 2 * (5 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hAcard]
    have h1 : (1.5 : ℝ) ^ 3 ≤ (5 : ℝ) ^ 2 := by norm_num
    have h2 : (1.5 : ℝ) ≤ (5 : ℝ) ^ (2 / 3 : ℝ) := by
      have hr := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (1.5 : ℝ) 3, ← Real.rpow_mul (by norm_num),
        show (3 : ℕ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (5 : ℝ) 2, ← Real.rpow_mul (by norm_num),
        show (2 : ℕ) * (1 / 3 : ℝ) = 2 / 3 by norm_num] at hr
      exact hr
    linarith
  have hP_le_p2 : (#(cartesianPointSet A) : ℝ) ≤ (5 : ℝ) ^ 2 := by
    rw [hPcard]
    norm_num
  exact ⟨h5prime, h5ne2, hAne, hAcard, hcutoff, hPcard, hScard, hShyp, hP_le_p2, hpinned⟩

end Witnesses

end Papers.arxiv_1610_03172
