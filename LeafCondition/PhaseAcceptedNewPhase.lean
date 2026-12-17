import LeafCondition.PhaseAcceptedPhaseStep
import LeafCondition.PhaseNoPairMarginal

/-! # Instantiations of the accepted phase step

The generic accepted `IsPhase` theorem is instantiated for the selected-pair
kernel and for the no-pair marginal kernel.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
lemma acceptedNewPhase_isPhase_selected
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    {J0 : ↥(rt.components D')} (hUsubJ0 : Uset ⊆ J0.1) (hyJ0 : yI.1 ∈ J0.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a η c1 : ℝ)
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    (hHge : c1 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H))
    (hHinj : ∀ s ∈ H, Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1))
    (hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        ≤ (Fintype.card ↥J : ℝ) * η / δ')
    (hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a
             then 1 else 0))
        ≤ a)
    (hSmall : (∑ J ∈ rt.components D', ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2)
    (hδ' : 0 ≤ δ') (ha : 0 < a) (hc1 : 0 < c1) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
        hU uI yI huU hyB r1 r2 hn D' J)
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H δ') δ' a (c1 / 2) := by
  refine rt.acceptedNewPhase_isPhase B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn D' (hD'.trans hDI) H δ' a η c1
    (fun J => rt.newRootKernelSelected B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 hn D' J) ?_ ?_ hH hHge hHinj hTbound hβbound hSmall
    hδ' ha hc1
  · intro J hJ
    exact rt.innerPhaseLaw_localCoord_extendedLaw B hpos hE D hDI K h δ τ c0 hphase
      hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2 J hJ
  · exact rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw B hpos hE D hDI K h δ τ c0
      hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hUsubJ0 hyJ0 hr1 hr2

set_option maxHeartbeats 3000000 in
lemma acceptedNewPhase_isPhase_noPair
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2) (hn : 0 < B.n)
    {D' : Finset V} (hD' : D' ⊆ D) (hDR : ∀ v ∈ rt.I, 0 < rt.dR v)
    (hyD' : yI.1 ∈ D')
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (H : Finset (rt.ExtSample U Uset yI)) (δ' a η c1 : ℝ)
    (hH : ∀ s ∈ H, rt.IsGlobalEmbedding B s.1)
    (hHge : c1 ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H))
    (hHinj : ∀ s ∈ H, Function.Injective (rt.phaseCoords D' (hD'.trans hDI) s.1))
    (hTbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedLocalT B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) > δ'))
        ≤ (Fintype.card ↥J : ℝ) * η / δ')
    (hβbound : ∀ (J : Finset V) (hJ : J ∈ rt.components D'),
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (fun s : rt.ExtSample U Uset yI =>
          rt.acceptedWeight B hpos D hDI K h yI H s *
            (if rt.acceptedCondMean B hpos hE D hDI K h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 hn D' H hJ (rt.localW J s.1) (rt.localB J s.1) < a
             then 1 else 0))
        ≤ a)
    (hSmall : (∑ J ∈ rt.components D', ((Fintype.card ↥J : ℝ) * η / δ' + a)) ≤ c1 / 2)
    (hδ' : 0 ≤ δ') (ha : 0 < a) (hc1 : 0 < c1) :
    rt.IsPhase B hpos hE D' (hD'.trans hDI)
      (fun J => rt.newRootKernelMarginal B hpos hn D J K)
      (rt.acceptedLocalWeightTrunc B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn D' H δ') δ' a (c1 / 2) := by
  refine rt.acceptedNewPhase_isPhase B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn D' (hD'.trans hDI) H δ' a η c1
    (fun J => rt.newRootKernelMarginal B hpos hn D J K) ?_ ?_ hH hHge hHinj hTbound
    hβbound hSmall hδ' ha hc1
  · intro J hJ
    exact rt.innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal B hpos hE D hDI
      K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2 J hJ
  · exact rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw_newRootKernelMarginal B hpos hE
      D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 h12 hn hD' hDR hyD' hr1 hr2

end LeafRootedTree

end LeafCondition
