import LeafCondition.PhaseNoPairGoodEvent
import LeafCondition.PhaseSupportStep
import LeafCondition.PhaseSupportEvent
import LeafCondition.PhaseStepData

/-! # The no-selected-pair phase step for the support event

This packages the support-event hypotheses for
`newPhase_isPhase_of_unselected_newRootKernelMarginal`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
lemma newPhase_isPhase_of_support_event_noPair
    {lam : ℝ} (hadm : rt.IsAdmissible lam)
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {Dstar : Finset V} (hDstarD : Dstar ⊆ D)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (ε : ℝ) (G : (↥rt.R → U) → (↥Dstar → U))
    (δ' a η c1 : ℝ) (hδ' : 0 < δ') (ha : 0 < a) (hc1 : 0 < c1)
    (hyD' : yI.1 ∈ Dstar)
    (hHge : c1 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) G))
    (hUnselV : ∀ (v : ↥rt.I), v.1 ∉ Dstar → ∀ q : (↥rt.R → U) → U,
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) G ∩
          Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1.1 v = q s.1.2)) ≤ η)
    (hSmall : (∑ J ∈ rt.components Dstar,
      ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2) :
    rt.IsPhase B hpos hE Dstar (hDstarD.trans hDI)
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)
      (rt.newLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn Dstar
        (rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) G)
        (rt.innerPhaseLaw B hpos hE Dstar
          (fun J => rt.newRootKernelMarginal B hpos hn D J K)) δ')
      δ' a (c1 / 2) := by
  classical
  let H := rt.supportEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB
    (Dstar := Dstar) (hDstarD.trans hDI) G
  have hSupportH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1 := by
    intro s hs
    have h := rt.supportEvent_subset_embeddingEvent B hpos hE K h τ ε hU uI huU hyB
      (hD' := hDstarD.trans hDI) (G := G) hs
    exact (rt.mem_embeddingEvent (B := B) (Uset := Uset) (yI := yI) (s := s)).mp h
  have hHinj : ∀ s ∈ H,
      Function.Injective (rt.phaseCoords Dstar (hDstarD.trans hDI) s.1) := by
    intro s hs
    have hmem : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB :=
      (Finset.mem_inter.mp hs).1
    exact rt.acceptanceEvent_phaseCoords_injective B hpos hE K h τ ε hU uI huU hyB
      (hD' := hDstarD.trans hDI) (s := s) hmem
  have hDet : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      ∀ s ∈ H, ∀ t ∈ H, s.1.2 = t.1.2 →
      ∀ b : ↥(rt.Bset J),
        s.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ =
          t.1.1 ⟨b.1, rt.Bset_subset_I J b.2⟩ := by
    intro J hJ s hs t ht hW b
    have hs' : s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) G) := by
      change s ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) G) at hs
      exact hs
    have ht' : t ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) G) := by
      change t ∈ rt.acceptanceEvent B hpos hE D hDI K h τ ε hU uI yI huU hyB ∩
        Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) G) at ht
      exact ht
    exact rt.supportEvent_xAssign_det B hpos hE K h τ ε hU uI huU hyB
      (hD' := hDstarD.trans hDI) G hJ hs' ht' hW b
  have hUnsel : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar)
      (v : ↥J) (q : (↥rt.R → U) → U),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.localX hJ s.1 v = q s.1.2)) ≤ η := by
    intro J hJ v q
    have hvI : v.1 ∈ rt.I := rt.component_subset_I hJ v.2
    have hvNot : v.1 ∉ Dstar :=
      (Finset.mem_sdiff.mp (rt.component_subset_I_sdiff hJ v.2)).2
    have hb := hUnselV ⟨v.1, hvI⟩ hvNot q
    have hfilter : Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        rt.localX hJ s.1 v = q s.1.2) =
      Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
        s.1.1 ⟨v.1, hvI⟩ = q s.1.2) := by
      apply Finset.ext
      intro s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hfilter]
    exact hb
  have hDR : ∀ v ∈ rt.I, 0 < rt.dR v := rt.dR_pos_of_admissible hadm
  exact rt.newPhase_isPhase_of_unselected_newRootKernelMarginal B hpos hE D hDI K h
    δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hDstarD hDR hyD' hr1 hr2 H δ' a η c1
    hδ' ha hc1 hSupportH (by simpa only [H] using hHge) hHinj hDet hUnsel hSmall

end LeafRootedTree

end LeafCondition
