import LeafCondition.PhaseAcceptedNewPhase
import LeafCondition.PhaseSupportStep
import LeafCondition.PhaseAcceptedUnselectedCombine

/-! # Accepted support-event phase step

This packages the accepted good-event lower-bound hypotheses for the support
event and produces the new accepted phase with pending set `Dstar`, using the
accepted `IsPhase` assembly.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
lemma acceptedNewPhase_isPhase_of_support_event
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {Dstar : Finset V} (hDstarD : Dstar ⊆ D)
    (G : (↥rt.R → U) → (↥Dstar → U)) (ε : ℝ)
    (K' : (J : Finset V) → RootKernel (U := U) rt J)
    (hC : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      (rt.innerPhaseLaw B hpos hE Dstar K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (rt.localCoordExt Uset yI hJ))
    (hDphase : (rt.innerPhaseLaw B hpos hE Dstar K').map
        (rt.phaseCoords Dstar (hDstarD.trans hDI)) =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).map
        (fun s : rt.ExtSample U Uset yI =>
          rt.phaseCoords Dstar (hDstarD.trans hDI) s.1))
    (δ' a η c1 : ℝ)
    (hδ' : 0 < δ') (ha : 0 < a) (hc1 : 0 < c1)
    (hHge : c1 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI
          (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) G)))
    (hUnselV : ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → U) → U,
        rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn
            (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) G) v q ≤ η)
    (hSmall : (∑ J ∈ rt.components Dstar,
      ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    rt.IsPhase B hpos hE Dstar (hDstarD.trans hDI) K'
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn Dstar
        (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) G) δ')
      δ' a (c1 / 2) := by
  classical
  let H : Finset (rt.ExtSample U Uset yI) :=
    rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
      (Dstar := Dstar) (hDstarD.trans hDI) G
  have hmemH : ∀ s ∈ H,
      s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) G) := by
    intro s hs
    simpa [H, supportEvent] using hs
  have hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1 := by
    intro s hs
    have hsAcc := (Finset.mem_inter.mp (hmemH s hs)).1
    exact ((rt.mem_acceptanceEvent (D := D) (hDI := hDI) (Uset := Uset)
      (B := B) (hpos := hpos) (hE := hE) (K := K) (h := h) (τ := τ) (ε := ε)
      (hU := hU) (uI := uI) (yI := yI) (huU := huU) (hyB := hyB)
      (s := s)).mp hsAcc).2.1
  have hHinj : ∀ s ∈ H, Function.Injective
      (rt.phaseCoords Dstar (hDstarD.trans hDI) s.1) := by
    intro s hs
    exact rt.acceptanceEvent_phaseCoords_injective B hpos hE K h τ ε hU uI
      huU hyB (hD' := hDstarD.trans hDI) (s := s)
      (Finset.mem_inter.mp (hmemH s hs)).1
  have hDet : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      ∀ s ∈ H, ∀ t ∈ H, s.1.2 = t.1.2 → ∀ b : ↥(rt.Bset J),
        s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ =
          t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ := by
    intro J hJ s hs t ht hW b
    have hs' := hmemH s hs
    have ht' := hmemH t ht
    exact rt.supportEvent_xAssign_det B hpos hE K h τ ε hU uI huU hyB
      (hD' := hDstarD.trans hDI) G hJ hs' ht' hW b
  have hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn Dstar H hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        ≤ (Fintype.card ↥J : ℝ) * η / δ' := by
    intro J hJ
    have hArgJ : ∀ v : ↥J, ∃ q : (↥rt.R → U) → U, ∀ s ∈ H,
        q s.1.2 =
          (rt.exists_argmax_acceptedLocalCondAtom B hpos hE D hDI K h δ τ c0 hphase
            hU uI yI huU hyB r1 r2 hn Dstar H hJ
            (rt.localW J s.1) (rt.localB J s.1) v).choose :=
      fun v => rt.exists_argmax_acceptedLocalCondAtom_representable B hpos hE D hDI K h
        δ τ c0 hphase hU uI yI huU hyB r1 r2 hn Dstar H hJ (hDet J hJ) v
    have hUnselJ : ∀ (v : ↥J) (q : (↥rt.R → U) → U),
        (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn).expect
          (fun s : rt.ExtSample U Uset yI =>
            rt.acceptedWeight B hpos D hDI K h yI H s *
              (if rt.localX hJ s.1 v = q s.1.2 then 1 else 0)) ≤ η := by
      intro v q
      have hvnot : v.1 ∉ Dstar :=
        (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hJ v.2)).2
      have hbound := hUnselV ⟨v.1, rt.component_subset_I hJ v.2⟩ hvnot q
      have hfun : (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.localX hJ s.1 v = q s.1.2 then 1 else 0))
          = (fun s : rt.ExtSample U Uset yI =>
            if s.1 ∈ xvEvent rt ⟨v.1, rt.component_subset_I hJ v.2⟩ q then
              rt.acceptedWeight B hpos D hDI K h yI
                (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
                  (Dstar := Dstar) (hDstarD.trans hDI) G) s else 0) := by
        funext s
        rw [show H = rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) G from rfl]
        by_cases hc : rt.localX hJ s.1 v = q s.1.2
        · have hc' : s.1 ∈ xvEvent rt ⟨v.1, rt.component_subset_I hJ v.2⟩ q := by
            simpa [xvEvent, localX, restrictX] using hc
          simp [hc, hc']
        · have hc' : s.1 ∉ xvEvent rt ⟨v.1, rt.component_subset_I hJ v.2⟩ q := by
            simpa [xvEvent, localX, restrictX] using hc
          simp [hc, hc']
      rw [hfun]
      simpa [acceptedAtomMass] using hbound
    exact rt.acceptedLocalT_gt_prob_le B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn Dstar H hJ η δ' hUnselJ hArgJ hδ'
  have hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 hn Dstar H hJ (rt.localW J s.1) (rt.localB J s.1) < a
             then 1 else 0))
        ≤ a := by
    intro J hJ
    exact rt.acceptedCondMean_bad_mass_le B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn Dstar H hJ a (le_of_lt ha)
  exact rt.acceptedNewPhase_isPhase B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU
    hyB r1 r2 hn Dstar (hDstarD.trans hDI) H δ' a η c1 K' hC hDphase hH hHge hHinj
    hTbound hβbound hSmall (le_of_lt hδ') ha hc1

end LeafRootedTree

end LeafCondition
