module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Maximizing the Sum of
   Radii of Disjoint Balls or Disks", arXiv:1607.02184, https://arxiv.org/abs/1607.02184, DOI:
   https://doi.org/10.20382/jocg.v8i1a12. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1607_02184.CloneGraphLeafSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Clone-Graph Correctness & Shortest-Path Preservation

Completes the post-order induction for `buildCloneAuxM` (`buildCloneAuxM_spec`) and deduces
`buildCloneGraphM_spec` and exact multi-source shortest-path preservation
(`digraphDist_cloneGraph_eq`) on top of the leaf-gadget specification in `CloneGraphLeafSpec.lean`.

## Main definitions

* `CloneGraphSpec`: top-level structural, degree, cut-localization, and edge-lifting specification
  of `buildCloneGraphM`.
* `cloneSources`: canonical clone-source predicate activating `lastClone[u]` for each source `u`.

## Main results

* `buildCloneAuxM_spec`, `buildCloneGraphM_spec`: degree `≤ 3`, nonnegative weights, `r`-truncation
  cut localization, and bidirectional 0-weight clone connectivity.
* `walk_clone_to_orig`, `walk_orig_to_clone`, `digraphDist_cloneGraph_eq`: exact preservation of
  multi-source shortest-path distances between `origDigraph w` and the clone graph.
-/

public section

namespace Papers.arxiv_1607_02184

open Finset Cslib Cslib.Algorithms.Lean.MaxFlow

private structure SepLinkSpec {n N : ℕ} (s : List (Fin n)) (off lCnt rCnt : ℕ)
    (hbS : off + s.length ≤ N) (leftTargets : Vector (Option (Fin N)) s.length)
    (st2 stF : CloneBuildState ℝ n N) : Prop where
  out_outside : ∀ x : Fin N, ¬ inRange off (off + (s.length + lCnt + rCnt)) x →
    vget stF.graph.outAdj x = vget st2.graph.outAdj x ∧
    stF.graph.inDeg x = st2.graph.inDeg x ∧
    vget stF.origVert x = vget st2.origVert x
  origVert_LR : ∀ x : Fin N, inRange (off + s.length) (off + s.length + lCnt + rCnt) x →
    vget stF.origVert x = vget st2.origVert x
  done_sep : ∀ (k : Fin s.length),
    vget stF.origVert ⟨off + k.val, by omega⟩ = s[k.val]'k.isLt ∧
    vget stF.lastClone (s[k.val]'k.isLt) = some ⟨off + k.val, by omega⟩ ∧
    stF.graph.outDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
    stF.graph.inDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
    (∀ lc, vget leftTargets k = some lc →
      stF.graph.HasEdge ⟨off + k.val, by omega⟩ lc 0 ∧
      stF.graph.HasEdge lc ⟨off + k.val, by omega⟩ 0) ∧
    (∀ rc, vget st2.lastClone (s[k.val]'k.isLt) = some rc →
      stF.graph.HasEdge ⟨off + k.val, by omega⟩ rc 0 ∧
      stF.graph.HasEdge rc ⟨off + k.val, by omega⟩ 0)
  lastClone_nonsep : ∀ v : Fin n, v ∉ s.toFinset → vget stF.lastClone v = vget st2.lastClone v
  deg_LR : ∀ x : Fin N, inRange (off + s.length) (off + s.length + lCnt + rCnt) x →
    (stF.graph.outDeg x ≤ 3 ∧ stF.graph.inDeg x ≤ 3) ∧
    ((∀ k : Fin s.length, vget st2.origVert x ≠ s[k.val]'k.isLt) →
      stF.graph.outDeg x = st2.graph.outDeg x ∧ stF.graph.inDeg x = st2.graph.inDeg x)
  edges_mono : ∀ a b d, st2.graph.HasEdge a b d → stF.graph.HasEdge a b d
  new_edges : ∀ a b d, stF.graph.HasEdge a b d → st2.graph.HasEdge a b d ∨
    (inRange off (off + (s.length + lCnt + rCnt)) a ∧
      inRange off (off + (s.length + lCnt + rCnt)) b ∧
      d = 0 ∧ vget stF.origVert a = vget stF.origVert b ∧
      ((off ≤ a.val ∧ a.val < off + s.length) ∨ (off ≤ b.val ∧ b.val < off + s.length)))

private theorem sepLinkLoop_spec {Q : Type} (inp : Q → ℝ) {n N : ℕ}
    (s : List (Fin n)) (hs_nd : s.Nodup) (off lCnt rCnt : ℕ)
    (hbS : off + s.length ≤ N) (hbound : off + (s.length + lCnt + rCnt) ≤ N)
    (leftTargets : Vector (Option (Fin N)) s.length) (st2 : CloneBuildState ℝ n N)
    (hst2_sep_fresh : ∀ (k : Fin s.length),
      st2.graph.outDeg ⟨off + k.val, by omega⟩ = 0 ∧
      st2.graph.inDeg ⟨off + k.val, by omega⟩ = 0)
    (hst2_degLR : ∀ x : Fin N, inRange (off + s.length) (off + s.length + lCnt + rCnt) x →
      st2.graph.outDeg x ≤ 3 ∧ st2.graph.inDeg x ≤ 3)
    (htargets : ∀ (k : Fin s.length), ∃ lc rc : Fin N,
      vget leftTargets k = some lc ∧
      inRange (off + s.length) (off + s.length + lCnt) lc ∧
      vget st2.origVert lc = s[k.val]'k.isLt ∧
      st2.graph.outDeg lc ≤ 2 ∧ st2.graph.inDeg lc ≤ 2 ∧
      vget st2.lastClone (s[k.val]'k.isLt) = some rc ∧
      inRange (off + s.length + lCnt) (off + s.length + lCnt + rCnt) rc ∧
      vget st2.origVert rc = s[k.val]'k.isLt ∧
      st2.graph.outDeg rc ≤ 2 ∧ st2.graph.inDeg rc ≤ 2) :
    SepLinkSpec s off lCnt rCnt hbS leftTargets st2
      ((forFinM s.length st2 (sepLinkStepM (Q := Q) 0 s off hbS leftTargets)).eval
        (RealOp.honest inp)) := by
  classical
  set lOff := off + s.length
  set rOff := off + s.length + lCnt
  let LoopInv (t : ℕ) (st : CloneBuildState ℝ n N) : Prop :=
    (∀ x : Fin N, ¬ inRange off (off + (s.length + lCnt + rCnt)) x →
      vget st.graph.outAdj x = vget st2.graph.outAdj x ∧
      st.graph.inDeg x = st2.graph.inDeg x ∧
      vget st.origVert x = vget st2.origVert x) ∧
    (∀ x : Fin N, inRange lOff (rOff + rCnt) x →
      vget st.origVert x = vget st2.origVert x) ∧
    (∀ (k : Fin s.length), k.val < t →
      vget st.origVert ⟨off + k.val, by omega⟩ = s[k.val]'k.isLt ∧
      vget st.lastClone (s[k.val]'k.isLt) = some ⟨off + k.val, by omega⟩ ∧
      st.graph.outDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
      st.graph.inDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
      (∀ lc, vget leftTargets k = some lc →
        st.graph.HasEdge ⟨off + k.val, by omega⟩ lc 0 ∧
        st.graph.HasEdge lc ⟨off + k.val, by omega⟩ 0) ∧
      (∀ rc, vget st2.lastClone (s[k.val]'k.isLt) = some rc →
        st.graph.HasEdge ⟨off + k.val, by omega⟩ rc 0 ∧
        st.graph.HasEdge rc ⟨off + k.val, by omega⟩ 0)) ∧
    (∀ (k : Fin s.length), t ≤ k.val →
      st.graph.outDeg ⟨off + k.val, by omega⟩ = 0 ∧
      st.graph.inDeg ⟨off + k.val, by omega⟩ = 0 ∧
      vget st.lastClone (s[k.val]'k.isLt) = vget st2.lastClone (s[k.val]'k.isLt)) ∧
    (∀ v : Fin n, v ∉ s.toFinset → vget st.lastClone v = vget st2.lastClone v) ∧
    (∀ x : Fin N, inRange lOff (rOff + rCnt) x →
      (st.graph.outDeg x ≤ 3 ∧ st.graph.inDeg x ≤ 3) ∧
      ((∀ k : Fin s.length, k.val < t → vget st2.origVert x ≠ s[k.val]'k.isLt) →
        st.graph.outDeg x = st2.graph.outDeg x ∧ st.graph.inDeg x = st2.graph.inDeg x)) ∧
    (∀ a b d, st2.graph.HasEdge a b d → st.graph.HasEdge a b d) ∧
    (∀ a b d, st.graph.HasEdge a b d → st2.graph.HasEdge a b d ∨
      (inRange off (off + (s.length + lCnt + rCnt)) a ∧
        inRange off (off + (s.length + lCnt + rCnt)) b ∧
        d = 0 ∧ vget st.origVert a = vget st.origVert b ∧
        ((off ≤ a.val ∧ a.val < off + s.length) ∨ (off ≤ b.val ∧ b.val < off + s.length))))
  have hLoop0 : LoopInv 0 st2 :=
    ⟨fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ hk ↦ by omega,
      fun k _ ↦ ⟨(hst2_sep_fresh k).1, (hst2_sep_fresh k).2, rfl⟩,
      fun _ _ ↦ rfl, fun x hx ↦ ⟨hst2_degLR x hx, fun _ ↦ ⟨rfl, rfl⟩⟩, fun _ _ _ h ↦ h,
      fun _ _ _ h ↦ Or.inl h⟩
  have hfin := eval_forFinM_inv (Q := Q) inp (n := s.length) (init := st2)
    (f := sepLinkStepM (Q := Q) 0 s off hbS leftTargets) (P := LoopInv) hLoop0
    (fun k st ⟨hout, hovLR, hdone, hrem, hnonsep, hdegLR, hmono, hnew⟩ ↦ by
      rw [eval_sepLinkStepM]
      dsimp only
      obtain ⟨lc, rc, hlc_t, hlc_in, hlc_ov, hlc_od, hlc_id,
        hrc_l, hrc_in, hrc_ov, hrc_od, hrc_id⟩ := htargets k
      have hremk := hrem k le_rfl
      rw [hlc_t, hremk.2.2, hrc_l]
      dsimp only
      let cid : Fin N := ⟨off + k.val, by omega⟩
      let g1 := st.graph.addBiEdge cid lc 0
      let g2 := g1.addBiEdge cid rc 0
      have hcid_in : inRange off (off + (s.length + lCnt + rCnt)) cid :=
        ⟨by dsimp [cid]; omega, by dsimp [cid]; omega⟩
      have hlc_inAll : inRange off (off + (s.length + lCnt + rCnt)) lc :=
        ⟨by omega, by omega⟩
      have hrc_inAll : inRange off (off + (s.length + lCnt + rCnt)) rc :=
        ⟨by omega, by omega⟩
      have hcid_ne_lc : cid ≠ lc := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cid] at this; omega
      have hcid_ne_rc : cid ≠ rc := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cid] at this; omega
      have hlc_ne_rc : lc ≠ rc := fun h ↦ by have := congrArg Fin.val h; omega
      have hs_inj : ∀ j : Fin s.length, j ≠ k → (s[j.val]'j.isLt) ≠ (s[k.val]'k.isLt) := by
        intro j hne heq
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp heq))
      have hlc_unmod : st.graph.outDeg lc = st2.graph.outDeg lc ∧
          st.graph.inDeg lc = st2.graph.inDeg lc :=
        (hdegLR lc ⟨hlc_in.1, by omega⟩).2 (fun j hj ↦ by
          rw [hlc_ov]; exact (hs_inj j (fun h ↦ by subst h; omega)).symm)
      have hrc_unmod : st.graph.outDeg rc = st2.graph.outDeg rc ∧
          st.graph.inDeg rc = st2.graph.inDeg rc :=
        (hdegLR rc ⟨by omega, hrc_in.2⟩).2 (fun j hj ↦ by
          rw [hrc_ov]; exact (hs_inj j (fun h ↦ by subst h; omega)).symm)
      have hg2_mono : ∀ a b d, st.graph.HasEdge a b d → g2.HasEdge a b d := by
        intro a b d he
        exact (AdjDigraph.hasEdge_addBiEdge ..).mpr
          (Or.inr (Or.inr ((AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inr he)))))
      have hg2_outDeg : ∀ x : Fin N, g2.outDeg x = st.graph.outDeg x +
          (if x = cid then 2 else 0) + (if x = lc then 1 else 0) + (if x = rc then 1 else 0) := by
        intro x; dsimp only [g2, g1]; rw [AdjDigraph.outDeg_addBiEdge, AdjDigraph.outDeg_addBiEdge]
        split_ifs <;> omega
      have hg2_inDeg : ∀ x : Fin N, g2.inDeg x = st.graph.inDeg x +
          (if x = cid then 2 else 0) + (if x = lc then 1 else 0) + (if x = rc then 1 else 0) := by
        intro x; dsimp only [g2, g1]; rw [AdjDigraph.inDeg_addBiEdge, AdjDigraph.inDeg_addBiEdge]
        split_ifs <;> omega
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
        fun v hv ↦ ?_, fun x hx ↦ ?_, fun a b d he ↦ hg2_mono a b d (hmono a b d he),
        fun a b d he ↦ ?_⟩
      · have hne1 : x ≠ cid := fun h ↦ hx (h ▸ hcid_in)
        have hne2 : x ≠ lc := fun h ↦ hx (h ▸ hlc_inAll)
        have hne3 : x ≠ rc := fun h ↦ hx (h ▸ hrc_inAll)
        refine ⟨?_, ?_, by rw [vget_vset_ne _ _ hne1.symm, (hout x hx).2.2]⟩
        · dsimp only [g2, g1]; rw [AdjDigraph.addBiEdge_eq, AdjDigraph.addBiEdge_eq]
          rw [AdjDigraph.outAdj_addEdge_ne _ _ hne3, AdjDigraph.outAdj_addEdge_ne _ _ hne1,
            AdjDigraph.outAdj_addEdge_ne _ _ hne2, AdjDigraph.outAdj_addEdge_ne _ _ hne1,
            (hout x hx).1]
        · rw [hg2_inDeg x]; simp [hne1, hne2, hne3, (hout x hx).2.1]
      · have hne : cid ≠ x := fun h ↦ by have := congrArg Fin.val h; dsimp [cid] at this; omega
        rw [vget_vset_ne _ _ hne, hovLR x hx]
      · by_cases hjk : j = k
        · subst hjk
          refine ⟨vget_vset_self _ _ _, vget_vset_self _ _ _, ?_, ?_, ?_, ?_⟩
          · rw [hg2_outDeg cid, ite_eq_left rfl, ite_eq_right hcid_ne_lc,
              ite_eq_right hcid_ne_rc, hremk.1]
          · rw [hg2_inDeg cid, ite_eq_left rfl, ite_eq_right hcid_ne_lc,
              ite_eq_right hcid_ne_rc, hremk.2.1]
          · intro lc' hlc'
            rw [hlc_t] at hlc'; cases hlc'
            exact ⟨(AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inr
              ((AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))),
              (AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inr
              ((AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
          · intro rc' hrc'
            rw [hrc_l] at hrc'; cases hrc'
            exact ⟨(AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
              (AdjDigraph.hasEdge_addBiEdge ..).mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · have hlt : j.val < k.val := by have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h); omega
          have hd := hdone j hlt
          let cj : Fin N := ⟨off + j.val, by omega⟩
          have hne_cid : cj ≠ cid := fun h ↦ by
            have := congrArg Fin.val h; dsimp [cj, cid] at this; omega
          have hne_lc : cj ≠ lc := fun h ↦ by have := congrArg Fin.val h; dsimp [cj] at this; omega
          have hne_rc : cj ≠ rc := fun h ↦ by have := congrArg Fin.val h; dsimp [cj] at this; omega
          refine ⟨by rw [vget_vset_ne _ _ hne_cid.symm]; exact hd.1,
            by rw [vget_vset_ne _ _ (hs_inj j hjk).symm]; exact hd.2.1,
            by
              rw [hg2_outDeg cj, ite_eq_right hne_cid, ite_eq_right hne_lc, ite_eq_right hne_rc]
              have := hd.2.2.1; dsimp [cj]; omega,
            by
              rw [hg2_inDeg cj, ite_eq_right hne_cid, ite_eq_right hne_lc, ite_eq_right hne_rc]
              have := hd.2.2.2.1; dsimp [cj]; omega,
            fun lc' hlc' ↦ ⟨hg2_mono _ _ _ (hd.2.2.2.2.1 lc' hlc').1,
              hg2_mono _ _ _ (hd.2.2.2.2.1 lc' hlc').2⟩,
            fun rc' hrc' ↦ ⟨hg2_mono _ _ _ (hd.2.2.2.2.2 rc' hrc').1,
              hg2_mono _ _ _ (hd.2.2.2.2.2 rc' hrc').2⟩⟩
      · have hne : j ≠ k := fun h ↦ by subst h; omega
        let cj : Fin N := ⟨off + j.val, by omega⟩
        have hne_cid : cj ≠ cid := fun h ↦ by
          have := congrArg Fin.val h; dsimp [cj, cid] at this; omega
        have hne_lc : cj ≠ lc := fun h ↦ by have := congrArg Fin.val h; dsimp [cj] at this; omega
        have hne_rc : cj ≠ rc := fun h ↦ by have := congrArg Fin.val h; dsimp [cj] at this; omega
        have hr := hrem j (by omega)
        exact ⟨by
            rw [hg2_outDeg cj, ite_eq_right hne_cid, ite_eq_right hne_lc, ite_eq_right hne_rc]
            have := hr.1; dsimp [cj]; omega,
          by
            rw [hg2_inDeg cj, ite_eq_right hne_cid, ite_eq_right hne_lc, ite_eq_right hne_rc]
            have := hr.2.1; dsimp [cj]; omega,
          by rw [vget_vset_ne _ _ (hs_inj j hne).symm]; exact hr.2.2⟩
      · have hne : (s[k.val]'k.isLt) ≠ v := fun heq ↦
          hv (List.mem_toFinset.mpr (heq ▸ List.getElem_mem _))
        rw [vget_vset_ne _ _ hne]
        exact hnonsep v hv
      · have hne_cid : x ≠ cid := fun h ↦ by have := congrArg Fin.val h; dsimp [cid] at this; omega
        constructor
        · by_cases hxlc : x = lc
          · subst hxlc
            rw [hg2_outDeg x, hg2_inDeg x]
            simp [hne_cid, hlc_ne_rc, hlc_unmod.1, hlc_unmod.2]; omega
          · by_cases hxrc : x = rc
            · subst hxrc
              rw [hg2_outDeg x, hg2_inDeg x]
              simp [hne_cid, hlc_ne_rc.symm, hrc_unmod.1, hrc_unmod.2]; omega
            · rw [hg2_outDeg x, hg2_inDeg x]
              simp [hne_cid, hxlc, hxrc, (hdegLR x hx).1.1, (hdegLR x hx).1.2]
        · intro hfor
          have hxlc : x ≠ lc := fun h ↦ by subst h; exact hfor k (by omega) hlc_ov
          have hxrc : x ≠ rc := fun h ↦ by subst h; exact hfor k (by omega) hrc_ov
          rw [hg2_outDeg x, hg2_inDeg x]
          simp only [ite_eq_right hne_cid, ite_eq_right hxlc, ite_eq_right hxrc, add_zero]
          exact (hdegLR x hx).2 (fun j hj ↦ hfor j (by omega))
      · dsimp only [g2, g1] at he
        rw [AdjDigraph.hasEdge_addBiEdge, AdjDigraph.hasEdge_addBiEdge] at he
        have hov_cid : vget (vset st.origVert cid (s[k.val]'k.isLt)) cid = s[k.val]'k.isLt :=
          vget_vset_self _ _ _
        have hov_lc : vget (vset st.origVert cid (s[k.val]'k.isLt)) lc = s[k.val]'k.isLt := by
          rw [vget_vset_ne _ _ hcid_ne_lc, hovLR lc ⟨hlc_in.1, by omega⟩, hlc_ov]
        have hov_rc : vget (vset st.origVert cid (s[k.val]'k.isLt)) rc = s[k.val]'k.isLt := by
          rw [vget_vset_ne _ _ hcid_ne_rc, hovLR rc ⟨by omega, hrc_in.2⟩, hrc_ov]
        rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | he'
        · exact Or.inr ⟨hrc_inAll, hcid_in, rfl, by rw [hov_rc, hov_cid],
            Or.inr ⟨by dsimp [cid]; omega, by dsimp [cid]; omega⟩⟩
        · exact Or.inr ⟨hcid_in, hrc_inAll, rfl, by rw [hov_cid, hov_rc],
            Or.inl ⟨by dsimp [cid]; omega, by dsimp [cid]; omega⟩⟩
        · exact Or.inr ⟨hlc_inAll, hcid_in, rfl, by rw [hov_lc, hov_cid],
            Or.inr ⟨by dsimp [cid]; omega, by dsimp [cid]; omega⟩⟩
        · exact Or.inr ⟨hcid_in, hlc_inAll, rfl, by rw [hov_cid, hov_lc],
            Or.inl ⟨by dsimp [cid]; omega, by dsimp [cid]; omega⟩⟩
        · rcases hnew a b d he' with h2 | ⟨ha, hb, hd0, hov, hsep_ab⟩
          · exact Or.inl h2
          · have hneA : cid ≠ a := by
              intro h; subst h
              have hdeg : 0 < st.graph.outDeg cid := by
                rw [AdjDigraph.outDeg_eq]
                exact List.length_pos_of_mem ((AdjDigraph.hasEdge_iff ..).mp he')
              have := hremk.1; dsimp [cid] at hdeg; omega
            have hneB : cid ≠ b := by
              intro h; subst h
              have hdeg : 0 < st.graph.inDeg cid := by
                rw [AdjDigraph.inDeg_eq]
                have hpos : 0 < ((vget st.graph.outAdj a).filter (fun e ↦ e.1 == cid)).length :=
                  List.length_pos_of_mem
                    (List.mem_filter.mpr ⟨(AdjDigraph.hasEdge_iff ..).mp he', by simp⟩)
                have hle := Finset.single_le_sum
                  (f := fun u : Fin N ↦
                    ((vget st.graph.outAdj u).filter (fun e ↦ e.1 == cid)).length)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
                omega
              have := hremk.2.1; dsimp [cid] at hdeg; omega
            rw [vget_vset_ne _ _ hneA, vget_vset_ne _ _ hneB]
            exact Or.inr ⟨ha, hb, hd0, hov, hsep_ab⟩)
  exact ⟨hfin.1, hfin.2.1, fun k ↦ hfin.2.2.1 k k.isLt, hfin.2.2.2.2.1,
    fun x hx ↦ ⟨(hfin.2.2.2.2.2.1 x hx).1, fun hfor ↦ (hfin.2.2.2.2.2.1 x hx).2 fun k _ ↦ hfor k⟩,
    hfin.2.2.2.2.2.2.1, hfin.2.2.2.2.2.2.2⟩

/-- Post-order inductive correctness of `buildCloneAuxM`. -/
theorem buildCloneAuxM_spec {Q : Type} (inp : Q → ℝ) {n N : ℕ}
    {G : SimpleGraph (Fin n)} {P : SepParams} {w : Fin n → Fin n → Option ℝ}
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    {U : Finset (Fin n)} {T' : SepTree (Fin n)}
    (hT' : IsSepHierarchyOn G P U T')
    (off : ℕ) (hbound : off + T'.cloneCount ≤ N)
    (st0 : CloneBuildState ℝ n N)
    (hfresh : ∀ x : Fin N, inRange off (off + T'.cloneCount) x →
      st0.graph.outDeg x = 0 ∧ st0.graph.inDeg x = 0) :
    CloneBlockSpec G w T' U off st0
      ((buildCloneAuxM wM 0 T' off hbound st0).eval (RealOp.honest inp)) := by
  classical
  induction hT' generalizing off st0 with
  | @leaf U vs hnd hset _ =>
    rw [eval_buildCloneAuxM_leaf]
    exact buildCloneLeafM_spec inp wM hw_eval hnd hset off hbound st0 hfresh
  | @node U vs l r s tl tr hnd hset hl_nd hr_nd hs_nd hlr hls hrs hunion hsep _ _ _ _
      htl htr ihl ihr =>
    rw [eval_buildCloneAuxM_node]
    dsimp only
    set lOff := off + s.length
    set rOff := off + s.length + tl.cloneCount
    have hcnt : (SepTree.node vs l r s tl tr).cloneCount =
        s.length + tl.cloneCount + tr.cloneCount := by simp
    have hbL : lOff + tl.cloneCount ≤ N := by omega
    have hbR : rOff + tr.cloneCount ≤ N := by omega
    have hbS : off + s.length ≤ N := by omega
    set st1 := (buildCloneAuxM wM 0 tl lOff hbL st0).eval (RealOp.honest inp)
    have hL := ihl lOff hbL st0 (fun x hx ↦ hfresh x ⟨by omega, by omega⟩)
    set leftTargets := (readSepTargetsM (R := ℝ) (Q := Q) s st1.lastClone).eval (RealOp.honest inp)
    have hfreshR : ∀ x : Fin N, inRange rOff (rOff + tr.cloneCount) x →
        st1.graph.outDeg x = 0 ∧ st1.graph.inDeg x = 0 := by
      intro x hx
      have hnotL : ¬ inRange lOff (lOff + tl.cloneCount) x := by
        rintro ⟨_, h2⟩; exact absurd hx.1 (by omega)
      have h0 := hfresh x ⟨by omega, by omega⟩
      exact ⟨by rw [AdjDigraph.outDeg_eq, hL.outAdj_outside x hnotL,
        ← AdjDigraph.outDeg_eq]; exact h0.1,
        by rw [hL.inDeg_outside x hnotL]; exact h0.2⟩
    set st2 := (buildCloneAuxM wM 0 tr rOff hbR st1).eval (RealOp.honest inp)
    have hR := ihr rOff hbR st1 hfreshR
    have hsubL : ∀ v, v ∈ l.toFinset ∪ s.toFinset → v ∈ U := by
      intro v hv; rw [← hunion]; simp only [mem_union] at hv ⊢; tauto
    have hsubR : ∀ v, v ∈ r.toFinset ∪ s.toFinset → v ∈ U := by
      intro v hv; rw [← hunion]; simp only [mem_union] at hv ⊢; tauto
    have hst2_sep_fresh : ∀ (k : Fin s.length),
        st2.graph.outDeg ⟨off + k.val, by omega⟩ = 0 ∧
        st2.graph.inDeg ⟨off + k.val, by omega⟩ = 0 := by
      intro k
      let x : Fin N := ⟨off + k.val, by omega⟩
      have hnL : ¬ inRange lOff (lOff + tl.cloneCount) x := by
        rintro ⟨h1, _⟩; dsimp [x] at h1; omega
      have hnR : ¬ inRange rOff (rOff + tr.cloneCount) x := by
        rintro ⟨h1, _⟩; dsimp [x] at h1; omega
      have h0 := hfresh x ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩
      exact ⟨by
        rw [AdjDigraph.outDeg_eq, hR.outAdj_outside x hnR, hL.outAdj_outside x hnL,
          ← AdjDigraph.outDeg_eq]
        exact h0.1,
        by rw [hR.inDeg_outside x hnR, hL.inDeg_outside x hnL]; exact h0.2⟩
    have hst2_degLR : ∀ x : Fin N, inRange lOff (rOff + tr.cloneCount) x →
        st2.graph.outDeg x ≤ 3 ∧ st2.graph.inDeg x ≤ 3 := by
      intro x hx
      by_cases hxL : x.val < rOff
      · have hnotR : ¬ inRange rOff (rOff + tr.cloneCount) x := by rintro ⟨h1, _⟩; omega
        have hd := hL.deg_le_three x ⟨hx.1, hxL⟩
        exact ⟨by
          rw [AdjDigraph.outDeg_eq, hR.outAdj_outside x hnotR, ← AdjDigraph.outDeg_eq]; exact hd.1,
          by rw [hR.inDeg_outside x hnotR]; exact hd.2⟩
      · exact hR.deg_le_three x ⟨by omega, hx.2⟩
    have htargets : ∀ (k : Fin s.length), ∃ lc rc : Fin N,
        vget leftTargets k = some lc ∧
        inRange lOff (lOff + tl.cloneCount) lc ∧
        vget st2.origVert lc = s[k.val]'k.isLt ∧
        st2.graph.outDeg lc ≤ 2 ∧ st2.graph.inDeg lc ≤ 2 ∧
        vget st2.lastClone (s[k.val]'k.isLt) = some rc ∧
        inRange rOff (rOff + tr.cloneCount) rc ∧
        vget st2.origVert rc = s[k.val]'k.isLt ∧
        st2.graph.outDeg rc ≤ 2 ∧ st2.graph.inDeg rc ≤ 2 := by
      intro k
      have hsmem : s[k.val]'k.isLt ∈ s.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
      obtain ⟨lc, hlc_eq, hlc_in, hlc_ov, hlc_od, hlc_id⟩ :=
        hL.lastClone_mem _ (Finset.mem_union_right _ hsmem)
      obtain ⟨rc, hrc_eq, hrc_in, hrc_ov, hrc_od, hrc_id⟩ :=
        hR.lastClone_mem _ (Finset.mem_union_right _ hsmem)
      have hlc_notR : ¬ inRange rOff (rOff + tr.cloneCount) lc := by rintro ⟨h1, _⟩; omega
      refine ⟨lc, rc, ?_, hlc_in, ?_, ?_, ?_, hrc_eq, hrc_in, hrc_ov, hrc_od, hrc_id⟩
      · rw [eval_readSepTargetsM, hlc_eq]
      · rw [hR.origVert_outside lc hlc_notR, hlc_ov]
      · rw [AdjDigraph.outDeg_eq, hR.outAdj_outside lc hlc_notR,
        ← AdjDigraph.outDeg_eq]; exact hlc_od
      · rw [hR.inDeg_outside lc hlc_notR]; exact hlc_id
    set stF := (forFinM s.length st2 (sepLinkStepM (Q := Q) 0 s off hbS leftTargets)).eval
      (RealOp.honest inp)
    have hLoop := sepLinkLoop_spec inp s hs_nd off tl.cloneCount tr.cloneCount hbS (by omega)
      leftTargets st2 hst2_sep_fresh hst2_degLR htargets
    have houtF := hLoop.out_outside
    have hovLRF := hLoop.origVert_LR
    have hdoneF : ∀ k : Fin s.length, k.val < s.length →
        vget stF.origVert ⟨off + k.val, by omega⟩ = s[k.val]'k.isLt ∧
        vget stF.lastClone (s[k.val]'k.isLt) = some ⟨off + k.val, by omega⟩ ∧
        stF.graph.outDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
        stF.graph.inDeg ⟨off + k.val, by omega⟩ ≤ 2 ∧
        (∀ lc, vget leftTargets k = some lc →
          stF.graph.HasEdge ⟨off + k.val, by omega⟩ lc 0 ∧
          stF.graph.HasEdge lc ⟨off + k.val, by omega⟩ 0) ∧
        (∀ rc, vget st2.lastClone (s[k.val]'k.isLt) = some rc →
          stF.graph.HasEdge ⟨off + k.val, by omega⟩ rc 0 ∧
          stF.graph.HasEdge rc ⟨off + k.val, by omega⟩ 0) :=
      fun k _ ↦ hLoop.done_sep k
    have hnonsepF := hLoop.lastClone_nonsep
    have hdegLRF : ∀ x : Fin N, inRange lOff (rOff + tr.cloneCount) x →
        (stF.graph.outDeg x ≤ 3 ∧ stF.graph.inDeg x ≤ 3) ∧
        ((∀ k : Fin s.length, k.val < s.length → vget st2.origVert x ≠ s[k.val]'k.isLt) →
          stF.graph.outDeg x = st2.graph.outDeg x ∧ stF.graph.inDeg x = st2.graph.inDeg x) :=
      fun x hx ↦ ⟨(hLoop.deg_LR x hx).1, fun hf ↦ (hLoop.deg_LR x hx).2 fun k ↦ hf k k.isLt⟩
    have hmonoF := hLoop.edges_mono
    have hnewF := hLoop.new_edges
    have hnot_in_LR : ∀ x : Fin N, ¬ inRange off (off +
      (SepTree.node vs l r s tl tr).cloneCount) x →
        ¬ inRange lOff (lOff + tl.cloneCount) x ∧ ¬ inRange rOff (rOff + tr.cloneCount) x := by
      intro x hx
      exact ⟨fun h ↦ hx ⟨by omega, by omega⟩, fun h ↦ hx ⟨by omega, by omega⟩⟩
    have hmono0 : ∀ a b d, st0.graph.HasEdge a b d → stF.graph.HasEdge a b d :=
      fun a b d h ↦ hmonoF a b d (hR.edges_mono a b d (hL.edges_mono a b d h))
    have hmono1 : ∀ a b d, st1.graph.HasEdge a b d → stF.graph.HasEdge a b d :=
      fun a b d h ↦ hmonoF a b d (hR.edges_mono a b d h)
    refine ⟨?_, ?_, ?_, ?_, hmono0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have ⟨hnL, hnR⟩ := hnot_in_LR x hx
      rw [(houtF x (hcnt ▸ hx)).1, hR.outAdj_outside x hnR, hL.outAdj_outside x hnL]
    · intro x hx
      have ⟨hnL, hnR⟩ := hnot_in_LR x hx
      rw [(houtF x (hcnt ▸ hx)).2.1, hR.inDeg_outside x hnR, hL.inDeg_outside x hnL]
    · intro x hx
      have ⟨hnL, hnR⟩ := hnot_in_LR x hx
      rw [(houtF x (hcnt ▸ hx)).2.2, hR.origVert_outside x hnR, hL.origVert_outside x hnL]
    · intro v hv
      have hns : v ∉ s.toFinset := fun h ↦ hv (hsubL v (Finset.mem_union_right _ h))
      have hnL : v ∉ l.toFinset ∪ s.toFinset := fun h ↦ hv (hsubL v h)
      have hnR : v ∉ r.toFinset ∪ s.toFinset := fun h ↦ hv (hsubR v h)
      rw [hnonsepF v hns, hR.lastClone_outside v hnR, hL.lastClone_outside v hnL]
    · intro a b d he
      rcases hnewF a b d he with h2 | ⟨ha, hb, _⟩
      · rcases hR.new_edges_inRange a b d h2 with h1 | ⟨ha, hb⟩
        · rcases hL.new_edges_inRange a b d h1 with h0 | ⟨ha, hb⟩
          · exact Or.inl h0
          · exact Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · exact Or.inr ⟨hcnt.symm ▸ ha, hcnt.symm ▸ hb⟩
    · intro x hx
      by_cases hxS : x.val < lOff
      · let k : Fin s.length := ⟨x.val - off, by omega⟩
        have hxeq : x = ⟨off + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hxeq, (hdoneF k k.isLt).1]
        exact hsubL _ (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem _)))
      · rw [hovLRF x ⟨by omega, by omega⟩]
        by_cases hxL : x.val < rOff
        · have hnR : ¬ inRange rOff (rOff + tr.cloneCount) x := by rintro ⟨h1, _⟩; omega
          rw [hR.origVert_outside x hnR]
          exact hsubL _ (hL.origVert_mem x ⟨by omega, hxL⟩)
        · exact hsubR _ (hR.origVert_mem x ⟨by omega, by omega⟩)
    · intro v hv
      by_cases hvs : v ∈ s.toFinset
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs)
        let k : Fin s.length := ⟨i, hi⟩
        have hd := hdoneF k hi
        exact ⟨⟨off + k.val, by omega⟩, hd.2.1,
          ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩, hd.1, hd.2.2.1, hd.2.2.2.1⟩
      · have hv' : v ∈ l.toFinset ∨ v ∈ r.toFinset := by
          rw [← hunion] at hv; simp only [mem_union] at hv; tauto
        rcases hv' with hvl | hvr
        · have hnR : v ∉ r.toFinset ∪ s.toFinset := by
            simp only [mem_union, not_or]
            exact ⟨Finset.disjoint_left.mp hlr hvl, hvs⟩
          obtain ⟨c, hc_eq, hc_in, hc_ov, hc_od, hc_id⟩ :=
            hL.lastClone_mem v (Finset.mem_union_left _ hvl)
          have hc_notR : ¬ inRange rOff (rOff + tr.cloneCount) c := by rintro ⟨h1, _⟩; omega
          have hc_ov2 : vget st2.origVert c = v := by rw [hR.origVert_outside c hc_notR, hc_ov]
          have hc_unmod := (hdegLRF c ⟨hc_in.1, by omega⟩).2 (fun k _ ↦ by
            rw [hc_ov2]; intro heq; exact hvs (List.mem_toFinset.mpr (heq ▸ List.getElem_mem _)))
          refine ⟨c, by rw [hnonsepF v hvs, hR.lastClone_outside v hnR, hc_eq],
            ⟨by omega, by omega⟩, by rw [hovLRF c ⟨hc_in.1, by omega⟩, hc_ov2], ?_, ?_⟩
          · rw [hc_unmod.1, AdjDigraph.outDeg_eq, hR.outAdj_outside c hc_notR,
              ← AdjDigraph.outDeg_eq]
            exact hc_od
          · rw [hc_unmod.2, hR.inDeg_outside c hc_notR]; exact hc_id
        · obtain ⟨c, hc_eq, hc_in, hc_ov, hc_od, hc_id⟩ :=
            hR.lastClone_mem v (Finset.mem_union_left _ hvr)
          have hc_unmod := (hdegLRF c ⟨by omega, hc_in.2⟩).2 (fun k _ ↦ by
            rw [hc_ov]; intro heq; exact hvs (List.mem_toFinset.mpr (heq ▸ List.getElem_mem _)))
          exact ⟨c, by rw [hnonsepF v hvs, hc_eq], ⟨by omega, by omega⟩,
            by rw [hovLRF c ⟨by omega, hc_in.2⟩, hc_ov],
            by rw [hc_unmod.1]; exact hc_od, by rw [hc_unmod.2]; exact hc_id⟩
    · intro x hx
      by_cases hxS : x.val < lOff
      · let k : Fin s.length := ⟨x.val - off, by omega⟩
        have hxeq : x = ⟨off + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hxeq]
        have hd := hdoneF k k.isLt
        omega
      · exact (hdegLRF x ⟨by omega, by omega⟩).1
    · intro a b d he hn0
      rcases hnewF a b d he with h2 | ⟨_, _, hd0, hov, _⟩
      · by_cases h1 : st1.graph.HasEdge a b d
        · rcases hL.new_edges_inRange a b d h1 with h0 | ⟨haL, hbL⟩
          · exact False.elim (hn0 h0)
          · have ha_notR : ¬ inRange rOff (rOff + tr.cloneCount) a := by rintro ⟨h, _⟩; omega
            have hb_notR : ¬ inRange rOff (rOff + tr.cloneCount) b := by rintro ⟨h, _⟩; omega
            rw [hovLRF a ⟨haL.1, by omega⟩, hovLRF b ⟨hbL.1, by omega⟩,
              hR.origVert_outside a ha_notR, hR.origVert_outside b hb_notR]
            exact hL.edge_sound a b d h1 hn0
        · rcases hR.new_edges_inRange a b d h2 with h1' | ⟨haR, hbR⟩
          · exact False.elim (h1 h1')
          · rw [hovLRF a ⟨by omega, haR.2⟩, hovLRF b ⟨by omega, hbR.2⟩]
            exact hR.edge_sound a b d h2 h1
      · exact Or.inl ⟨hd0, hov⟩
    · intro x hx c hc
      by_cases hxS : x.val < lOff
      · let k : Fin s.length := ⟨x.val - off, by omega⟩
        have hxeq : x = ⟨off + k.val, by omega⟩ := by ext; dsimp [k]; omega
        rw [hxeq] at hc ⊢
        rw [(hdoneF k k.isLt).1, (hdoneF k k.isLt).2.1] at hc
        cases hc
        exact ⟨⟨.nil, by simp⟩, ⟨.nil, by simp⟩⟩
      · rw [hovLRF x ⟨by omega, by omega⟩] at hc
        by_cases hxL : x.val < rOff
        · have hx_notR : ¬ inRange rOff (rOff + tr.cloneCount) x := by rintro ⟨h, _⟩; omega
          have hovx : vget st2.origVert x = vget st1.origVert x := hR.origVert_outside x hx_notR
          rw [hovx] at hc
          set v := vget st1.origVert x
          by_cases hvs : v ∈ s.toFinset
          · obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs)
            let k : Fin s.length := ⟨i, hi⟩
            have hdk := hdoneF k hi
            rw [← hv_eq, hdk.2.1] at hc
            cases hc
            obtain ⟨lc, _, hlc_t, _, _, _, _, _, _, _, _, _⟩ := htargets k
            have hlc1 : vget st1.lastClone v = some lc := by
              rw [← hv_eq, ← eval_readSepTargetsM inp s st1.lastClone k]; exact hlc_t
            obtain ⟨⟨p1, hp1⟩, ⟨q1, hq1⟩⟩ := hL.zero_walk_to_last x ⟨by omega, hxL⟩ lc hlc1
            obtain ⟨p1', hp1'⟩ := p1.map_mono hmono1
            obtain ⟨q1', hq1'⟩ := q1.map_mono hmono1
            have hlink := hdk.2.2.2.2.1 lc hlc_t
            exact ⟨⟨p1'.append (.cons hlink.2 .nil),
              by simp [DWalk.weight_append, hp1', hp1]⟩,
              ⟨.cons hlink.1 q1', by simp [ hq1', hq1]⟩⟩
          · have hvL : v ∈ l.toFinset ∪ s.toFinset := hL.origVert_mem x ⟨by omega, hxL⟩
            have hvl : v ∈ l.toFinset := (Finset.mem_union.mp hvL).resolve_right hvs
            have hnR : v ∉ r.toFinset ∪ s.toFinset := by
              simp only [mem_union, not_or]
              exact ⟨Finset.disjoint_left.mp hlr hvl, hvs⟩
            rw [hnonsepF v hvs, hR.lastClone_outside v hnR] at hc
            obtain ⟨⟨p1, hp1⟩, ⟨q1, hq1⟩⟩ := hL.zero_walk_to_last x ⟨by omega, hxL⟩ c hc
            obtain ⟨p1', hp1'⟩ := p1.map_mono hmono1
            obtain ⟨q1', hq1'⟩ := q1.map_mono hmono1
            exact ⟨⟨p1', hp1'.trans hp1⟩, ⟨q1', hq1'.trans hq1⟩⟩
        · set v := vget st2.origVert x
          by_cases hvs : v ∈ s.toFinset
          · obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs)
            let k : Fin s.length := ⟨i, hi⟩
            have hdk := hdoneF k hi
            rw [← hv_eq, hdk.2.1] at hc
            cases hc
            obtain ⟨_, rc, _, _, _, _, _, hrc_l, _, _, _, _⟩ := htargets k
            have hrc2 : vget st2.lastClone v = some rc := by rw [← hv_eq]; exact hrc_l
            obtain ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩⟩ := hR.zero_walk_to_last x ⟨by omega, by omega⟩ rc hrc2
            obtain ⟨p2', hp2'⟩ := p2.map_mono hmonoF
            obtain ⟨q2', hq2'⟩ := q2.map_mono hmonoF
            have hlink := hdk.2.2.2.2.2 rc hrc_l
            exact ⟨⟨p2'.append (.cons hlink.2 .nil),
              by simp [DWalk.weight_append, hp2', hp2]⟩,
              ⟨.cons hlink.1 q2', by simp [ hq2', hq2]⟩⟩
          · rw [hnonsepF v hvs] at hc
            obtain ⟨⟨p2, hp2⟩, ⟨q2, hq2⟩⟩ := hR.zero_walk_to_last x ⟨by omega, by omega⟩ c hc
            obtain ⟨p2', hp2'⟩ := p2.map_mono hmonoF
            obtain ⟨q2', hq2'⟩ := q2.map_mono hmonoF
            exact ⟨⟨p2', hp2'.trans hp2⟩, ⟨q2', hq2'.trans hq2⟩⟩
    · intro u hu v hv hadj d hwd
      have hu' : u ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := hunion.symm ▸ hu
      have hv' : v ∈ l.toFinset ∪ r.toFinset ∪ s.toFinset := hunion.symm ▸ hv
      simp only [mem_union] at hu' hv'
      have hcase : (u ∈ l.toFinset ∪ s.toFinset ∧ v ∈ l.toFinset ∪ s.toFinset) ∨
          (u ∈ r.toFinset ∪ s.toFinset ∧ v ∈ r.toFinset ∪ s.toFinset) := by
        rcases hu' with (hul | hur) | hus <;> rcases hv' with (hvl | hvr) | hvs
        · exact Or.inl ⟨mem_union_left _ hul, mem_union_left _ hvl⟩
        · exact False.elim (hsep u (List.mem_toFinset.mp hul) v (List.mem_toFinset.mp hvr) hadj)
        · exact Or.inl ⟨mem_union_left _ hul, mem_union_right _ hvs⟩
        · exact False.elim
            (hsep v (List.mem_toFinset.mp hvl) u (List.mem_toFinset.mp hur) hadj.symm)
        · exact Or.inr ⟨mem_union_left _ hur, mem_union_left _ hvr⟩
        · exact Or.inr ⟨mem_union_left _ hur, mem_union_right _ hvs⟩
        · exact Or.inl ⟨mem_union_right _ hus, mem_union_left _ hvl⟩
        · exact Or.inr ⟨mem_union_right _ hus, mem_union_left _ hvr⟩
        · exact Or.inl ⟨mem_union_right _ hus, mem_union_right _ hvs⟩
      rcases hcase with ⟨huL, hvL⟩ | ⟨huR, hvR⟩
      · obtain ⟨a, b, haL, hbL, hoa, hob, hab⟩ := hL.orig_edge_lifted u huL v hvL hadj d hwd
        have ha_notR : ¬ inRange rOff (rOff + tr.cloneCount) a := by rintro ⟨h, _⟩; omega
        have hb_notR : ¬ inRange rOff (rOff + tr.cloneCount) b := by rintro ⟨h, _⟩; omega
        exact ⟨a, b, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          by rw [hovLRF a ⟨haL.1, by omega⟩, hR.origVert_outside a ha_notR, hoa],
          by rw [hovLRF b ⟨hbL.1, by omega⟩, hR.origVert_outside b hb_notR, hob],
          hmono1 a b d hab⟩
      · obtain ⟨a, b, haR, hbR, hoa, hob, hab⟩ := hR.orig_edge_lifted u huR v hvR hadj d hwd
        exact ⟨a, b, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          by rw [hovLRF a ⟨by omega, haR.2⟩, hoa],
          by rw [hovLRF b ⟨by omega, hbR.2⟩, hob],
          hmonoF a b d hab⟩
    · intro rr a b d he hn0
      by_cases hle : vs.length ≤ rr
      · left
        rw [SepTree.inSameTruncLeaf_node, ite_eq_left hle, hcnt]
        have h1L : off ≤ lOff := Nat.le_add_right off s.length
        have h2L : lOff + tl.cloneCount ≤ off + (s.length + tl.cloneCount + tr.cloneCount) := by
          dsimp only [lOff]; omega
        have h1R : off ≤ rOff := by dsimp only [rOff]; omega
        have h2R : rOff + tr.cloneCount ≤ off + (s.length + tl.cloneCount + tr.cloneCount) := by
          dsimp only [rOff]; omega
        rcases hnewF a b d he with h2 | ⟨ha, hb, _⟩
        · rcases hR.new_edges_inRange a b d h2 with h1 | ⟨ha, hb⟩
          · rcases hL.new_edges_inRange a b d h1 with h0 | ⟨ha, hb⟩
            · exact False.elim (hn0 h0)
            · exact ⟨h1L.trans ha.1, lt_of_lt_of_le ha.2 h2L,
                h1L.trans hb.1, lt_of_lt_of_le hb.2 h2L⟩
          · exact ⟨h1R.trans ha.1, lt_of_lt_of_le ha.2 h2R,
              h1R.trans hb.1, lt_of_lt_of_le hb.2 h2R⟩
        · exact ⟨ha.1, ha.2, hb.1, hb.2⟩
      · rw [SepTree.inSameTruncLeaf_node, SepTree.isHighSep_node, SepTree.isHighSep_node,
          ite_eq_right hle, ite_eq_right hle, ite_eq_right hle]
        rcases hnewF a b d he with h2 | ⟨_, _, _, _, hsep_ab⟩
        · by_cases h1 : st1.graph.HasEdge a b d
          · rcases hL.cut_localized rr a b d h1 hn0 with hs | ha | hb
            · exact Or.inl (Or.inl hs)
            · exact Or.inr (Or.inl (Or.inr (Or.inl ha)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
          · rcases hR.cut_localized rr a b d h2 h1 with hs | ha | hb
            · exact Or.inl (Or.inr hs)
            · exact Or.inr (Or.inl (Or.inr (Or.inr ha)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
        · rcases hsep_ab with ha | hb
          · exact Or.inr (Or.inl (Or.inl ha))
          · exact Or.inr (Or.inr (Or.inl hb))

/-! ### Top-Level Specification & Exact Shortest-Path Preservation -/

/-- Complete structural, degree, cut-localization, and edge-lifting specification of
`buildCloneGraphM`. -/
structure CloneGraphSpec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → Fin n → Option ℝ)
    (T : SepTree (Fin n)) (st : CloneBuildState ℝ n T.cloneCount) : Prop where
  deg_le_three : ∀ x : Fin T.cloneCount, st.graph.outDeg x ≤ 3 ∧ st.graph.inDeg x ≤ 3
  nonneg_weights : st.graph.NonnegWeights
  lastClone_exists : ∀ v : Fin n, ∃ c : Fin T.cloneCount,
    vget st.lastClone v = some c ∧ vget st.origVert c = v
  edge_sound : ∀ a b d, st.graph.HasEdge a b d →
    (d = 0 ∧ vget st.origVert a = vget st.origVert b) ∨
      w (vget st.origVert a) (vget st.origVert b) = some d
  zero_walk_to_last : ∀ (x c : Fin T.cloneCount),
    vget st.lastClone (vget st.origVert x) = some c →
      (∃ p : DWalk st.graph x c, p.weight = 0) ∧
      (∃ q : DWalk st.graph c x, q.weight = 0)
  orig_edge_lifted : ∀ u v : Fin n, G.Adj u v → ∀ d, w u v = some d →
    ∃ a b : Fin T.cloneCount,
      vget st.origVert a = u ∧ vget st.origVert b = v ∧ st.graph.HasEdge a b d
  cut_localized : ∀ r a b d, st.graph.HasEdge a b d →
    T.inSameTruncLeaf r 0 a.val b.val ∨ T.isHighSep r 0 a.val ∨ T.isHighSep r 0 b.val

theorem buildCloneGraphM_spec {Q : Type} (inp : Q → ℝ) {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} {P : SepParams} {T : SepTree (Fin n)}
    (hT : IsSepHierarchy G P T)
    {w : Fin n → Fin n → Option ℝ}
    (wM : Fin n → Fin n → RealM ℝ Q (Option ℝ))
    (hw_eval : ∀ u v, (wM u v).eval (RealOp.honest inp) = w u v)
    (hw_nonneg : ∀ u v d, w u v = some d → 0 ≤ d) :
    CloneGraphSpec G w T ((buildCloneGraphM hn wM T).eval (RealOp.honest inp)) := by
  rw [eval_buildCloneGraphM]
  have hT' : IsSepHierarchyOn G P Finset.univ T := (isSepHierarchy_iff).mp hT
  have hblk := buildCloneAuxM_spec inp wM hw_eval hT' 0 (by omega)
    { graph := AdjDigraph.empty ℝ T.cloneCount
      lastClone := Vector.replicate n none
      origVert := Vector.replicate T.cloneCount ⟨0, hn⟩ }
    (fun x _ ↦ ⟨AdjDigraph.outDeg_empty x, AdjDigraph.inDeg_empty x⟩)
  refine ⟨fun x ↦ hblk.deg_le_three x ⟨Nat.zero_le _, by simp⟩,
    (AdjDigraph.nonnegWeights_iff _).mpr fun a b d he ↦ ?_, fun v ↦ ?_,
    fun a b d he ↦ hblk.edge_sound a b d he (AdjDigraph.hasEdge_empty a b d),
    fun x c hc ↦ hblk.zero_walk_to_last x ⟨Nat.zero_le _, by simp⟩ c hc,
    fun u v hadj d hwd ↦ ?_,
    fun r a b d he ↦ hblk.cut_localized r a b d he (AdjDigraph.hasEdge_empty a b d)⟩
  · rcases hblk.edge_sound a b d he (AdjDigraph.hasEdge_empty a b d) with ⟨rfl, _⟩ | hwd
    · exact le_rfl
    · exact hw_nonneg _ _ _ hwd
  · obtain ⟨c, hc_eq, _, hc_ov, _, _⟩ := hblk.lastClone_mem v (Finset.mem_univ v)
    exact ⟨c, hc_eq, hc_ov⟩
  · obtain ⟨a, b, _, _, hoa, hob, hab⟩ :=
      hblk.orig_edge_lifted u (Finset.mem_univ u) v (Finset.mem_univ v) hadj d hwd
    exact ⟨a, b, hoa, hob, hab⟩

/-- Every directed walk in the clone graph projects to a directed walk of equal weight in
`origDigraph w`. -/
theorem walk_clone_to_orig {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → Option ℝ}
    {T : SepTree (Fin n)} {st : CloneBuildState ℝ n T.cloneCount}
    (hspec : CloneGraphSpec G w T st) {x y : Fin T.cloneCount} (p : DWalk st.graph x y) :
    ∃ q : DWalk (origDigraph w) (vget st.origVert x) (vget st.origVert y),
      q.weight = p.weight := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b t d he rest ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hspec.edge_sound a b d he with ⟨rfl, hov⟩ | hwd
    · rw [hov]
      exact ⟨q, by simp [hq]⟩
    · exact ⟨.cons ((hasEdge_origDigraph w _ _ _).mpr hwd) q, by simp [hq]⟩

/-- Every directed walk in `origDigraph w` (supported on edges of `G`) lifts to a directed walk
of equal weight between any clones of its endpoints. -/
theorem walk_orig_to_clone {n : ℕ} {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {T : SepTree (Fin n)} {st : CloneBuildState ℝ n T.cloneCount}
    (hspec : CloneGraphSpec G w T st) {u v : Fin n} (q : DWalk (origDigraph w) u v)
    {x y : Fin T.cloneCount} (hx : vget st.origVert x = u) (hy : vget st.origVert y = v) :
    ∃ p : DWalk st.graph x y, p.weight = q.weight := by
  induction q generalizing x with
  | @nil u =>
    obtain ⟨c, hc_eq, _⟩ := hspec.lastClone_exists u
    have ⟨⟨p1, hp1⟩, _⟩ := hspec.zero_walk_to_last x c (hx.symm ▸ hc_eq)
    have ⟨_, ⟨p2, hp2⟩⟩ := hspec.zero_walk_to_last y c (hy.symm ▸ hc_eq)
    exact ⟨p1.append p2, by simp [DWalk.weight_append, hp1, hp2]⟩
  | @cons u b t d he rest ih =>
    have hwd : w u b = some d := (hasEdge_origDigraph w u b d).mp he
    obtain ⟨a', b', hoa', hob', he'⟩ := hspec.orig_edge_lifted u b (hw_supp u b d hwd) d hwd
    obtain ⟨c, hc_eq, _⟩ := hspec.lastClone_exists u
    have ⟨⟨p1, hp1⟩, _⟩ := hspec.zero_walk_to_last x c (hx.symm ▸ hc_eq)
    have ⟨_, ⟨p2, hp2⟩⟩ := hspec.zero_walk_to_last a' c (hoa'.symm ▸ hc_eq)
    obtain ⟨pRest, hpRest⟩ := ih hob' hy
    exact ⟨(p1.append p2).append (.cons he' pRest),
      by simp [DWalk.weight_append, hp1, hp2, hpRest]⟩

/-- Canonical clone-source predicate activating the unique representative `lastClone[u]` for each
original source `u`. -/
def cloneSources {n N : ℕ} (st : CloneBuildState ℝ n N) (sources : Fin n → Prop)
    (x : Fin N) : Prop :=
  ∃ u : Fin n, sources u ∧ vget st.lastClone u = some x

/-- Exact multi-source shortest-path distance preservation between `origDigraph w` and the
separator-aligned clone graph. -/
theorem digraphDist_cloneGraph_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n → Fin n → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {T : SepTree (Fin n)} {st : CloneBuildState ℝ n T.cloneCount}
    (hspec : CloneGraphSpec G w T st) (sources : Fin n → Prop) (x : Fin T.cloneCount) :
    digraphDist st.graph (cloneSources st sources) x =
      digraphDist (origDigraph w) sources (vget st.origVert x) := by
  apply le_antisymm
  · apply le_digraphDist
    intro u q hu
    obtain ⟨sc, hsc_eq, hsc_ov⟩ := hspec.lastClone_exists u
    obtain ⟨p, hp⟩ := walk_orig_to_clone hw_supp hspec q hsc_ov rfl
    rw [← hp]
    exact digraphDist_le_weight ⟨u, hu, hsc_eq⟩ p
  · apply le_digraphDist
    intro sc p ⟨u, hu, hsc_eq⟩
    obtain ⟨c', hc'_eq, hc'_ov⟩ := hspec.lastClone_exists u
    rw [hsc_eq] at hc'_eq
    cases hc'_eq
    obtain ⟨q, hq⟩ := walk_clone_to_orig hspec p
    rw [← hq]
    exact digraphDist_le_weight (hc'_ov.symm ▸ hu) q

theorem digraphDist_cloneGraph_lastClone {n : ℕ} {G : SimpleGraph (Fin n)}
    {w : Fin n → Fin n → Option ℝ}
    (hw_supp : ∀ u v d, w u v = some d → G.Adj u v)
    {T : SepTree (Fin n)} {st : CloneBuildState ℝ n T.cloneCount}
    (hspec : CloneGraphSpec G w T st) (sources : Fin n → Prop)
    {v : Fin n} {c : Fin T.cloneCount} (hc : vget st.lastClone v = some c) :
    digraphDist st.graph (cloneSources st sources) c = digraphDist (origDigraph w) sources v := by
  obtain ⟨c', hc'_eq, hc'_ov⟩ := hspec.lastClone_exists v
  rw [hc] at hc'_eq; cases hc'_eq
  rw [digraphDist_cloneGraph_eq hw_supp hspec sources c, hc'_ov]

end Papers.arxiv_1607_02184
