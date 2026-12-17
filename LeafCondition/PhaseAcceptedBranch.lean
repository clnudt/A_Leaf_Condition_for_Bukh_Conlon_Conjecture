import LeafCondition.PhaseAcceptedSupportStep
import LeafCondition.PhaseSupportSequence
import LeafCondition.PhaseStepData

/-! # Accepted branch sequence assemblies

Instantiates the accepted support-event phase step along a subsequence for the
selected-pair and no-pair kernels, with the accepted-mass lower and unselected
bounds.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
theorem exists_phase_sequence_selected_accepted
    {k : ℕ} {κ lam : ℝ} (hadm : rt.IsAdmissible lam)
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε)
    (f : ℕ → ℕ) (hfmono : StrictMono f) (hfle : ∀ j, j ≤ f j)
    (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).expect
        (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j)) (h (f j))
          yI
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))))
    (b : ℕ → ℝ) (hbpos : ∀ j : ℕ, 0 < b j)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        rt.acceptedAtomMass (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
            r1 r2 (S.hnAt (f j))
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
              (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) v q ≤ b j)
    (hyOut : yI.1 ∉ Dstar) :
    ∃ (a : ℝ) (δ' : ℕ → ℝ),
      (0 < a) ∧ (∀ j : ℕ, 0 < δ' j) ∧
      Filter.Tendsto δ' Filter.atTop (𝓝 0) ∧
      ∀ j : ℕ,
        let K' : (J : Finset V) → RootKernel (U := S.W (f j)) rt J :=
          fun J => rt.newRootKernelSelected (S.B (f j)) (S.hposAt (f j))
            (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
            (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar J
        let H := rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
          D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)
        let h' := rt.acceptedLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
          (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H (δ' j)
        rt.IsPhase (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar
          (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2) := by
  classical
  let N : ℕ := Fintype.card ↥rt.I
  have hN : ∀ J ∈ rt.components Dstar,
      (Fintype.card ↥J : ℝ) ≤ (N : ℝ) := by
    intro J hJ
    have hinj : Function.Injective
        (fun x : ↥J => (⟨x.1, rt.component_subset_I hJ x.2⟩ : ↥rt.I)) := by
      intro a b hab
      exact Subtype.ext (congrArg (fun x : ↥rt.I => x.1) hab)
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  obtain ⟨a, δ', ha0, hδ'0, hδ't, hsmall⟩ :=
    rt.exists_small_phase_parameters Dstar c1 hc1 N hN b hbpos hb0
  obtain ⟨J0, hUsubJ0, hyJ0⟩ :=
    rt.exists_component_containing_Uset hDstarD hU uI yI huU huy hyOut
  have hDR : ∀ v ∈ rt.I, 0 < rt.dR v := rt.dR_pos_of_admissible hadm
  refine ⟨a, δ', ha0, hδ'0, hδ't, ?_⟩
  intro j
  let B := S.B (f j)
  let hposj := S.hposAt (f j)
  let hEj := S.hEAt (f j)
  let Kj := Kfun (f j)
  let hj := h (f j)
  let δj := δ (f j)
  let hphasej := hphase (f j)
  let hnj := S.hnAt (f j)
  let K' : (J : Finset V) → RootKernel (U := S.W (f j)) rt J :=
    fun J => rt.newRootKernelSelected B hposj hEj D hDI Kj hj δj τ c0 hphasej
      hU uI yI huU hyB r1 r2 hnj Dstar J
  have hC : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      (rt.innerPhaseLaw B hposj hEj Dstar K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hposj hEj D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB
        r1 r2 hnj).map (rt.localCoordExt Uset yI hJ) := by
    intro J hJ
    exact rt.innerPhaseLaw_localCoord_extendedLaw B hposj hEj D hDI Kj hj δj τ c0
      hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD hDR hUsubJ0 hyJ0 hr1 hr2 J hJ
  have hDphase : (rt.innerPhaseLaw B hposj hEj Dstar K').map
        (rt.phaseCoords Dstar (hDstarD.trans hDI)) =
      (rt.extendedLaw B hposj hEj D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB
        r1 r2 hnj).map
        (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
          rt.phaseCoords Dstar (hDstarD.trans hDI) s.1) := by
    exact rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw B hposj hEj D hDI Kj hj
      δj τ c0 hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD hDR hUsubJ0 hyJ0 hr1 hr2
  exact rt.acceptedNewPhase_isPhase_of_support_event B hposj hEj D hDI Kj hj δj τ c0
    hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD (gstar j) ε K' hC hDphase
    (δ' j) a (b j) c1 (hδ'0 j) ha0 hc1
    (by simpa [B, hposj, hEj, Kj, hj, δj, hphasej, hnj] using hpos j)
    (by
      intro v hv q
      exact hunsel j v hv q)
    (hsmall j)

set_option maxHeartbeats 3000000 in
theorem exists_phase_sequence_noPair_accepted
    {k : ℕ} {κ lam : ℝ} (hadm : rt.IsAdmissible lam)
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (huy : rt.G.Adj uI.1 yI.1)
    (hr1 : rt.rootParent ⟨r1.1, rt.Rset_subset_R D r1.2⟩ = yI)
    (hr2 : rt.rootParent ⟨r2.1, rt.Rset_subset_R D r2.2⟩ = yI)
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε)
    (f : ℕ → ℕ) (hfmono : StrictMono f) (hfle : ∀ j, j ≤ f j)
    (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).expect
        (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j)) (h (f j))
          yI
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))))
    (b : ℕ → ℝ) (hbpos : ∀ j : ℕ, 0 < b j)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        rt.acceptedAtomMass (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
            r1 r2 (S.hnAt (f j))
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
              (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) v q ≤ b j)
    (hyIn : yI.1 ∈ Dstar) :
    ∃ (a : ℝ) (δ' : ℕ → ℝ),
      (0 < a) ∧ (∀ j : ℕ, 0 < δ' j) ∧
      Filter.Tendsto δ' Filter.atTop (𝓝 0) ∧
      ∀ j : ℕ,
        let K' : (J : Finset V) → RootKernel (U := S.W (f j)) rt J :=
          fun J => rt.newRootKernelMarginal (S.B (f j)) (S.hposAt (f j))
            (S.hnAt (f j)) D J (Kfun (f j))
        let H := rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
          D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)
        let h' := rt.acceptedLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
          (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H (δ' j)
        rt.IsPhase (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar
          (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2) := by
  classical
  let N : ℕ := Fintype.card ↥rt.I
  have hN : ∀ J ∈ rt.components Dstar,
      (Fintype.card ↥J : ℝ) ≤ (N : ℝ) := by
    intro J hJ
    have hinj : Function.Injective
        (fun x : ↥J => (⟨x.1, rt.component_subset_I hJ x.2⟩ : ↥rt.I)) := by
      intro a b hab
      exact Subtype.ext (congrArg (fun x : ↥rt.I => x.1) hab)
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  obtain ⟨a, δ', ha0, hδ'0, hδ't, hsmall⟩ :=
    rt.exists_small_phase_parameters Dstar c1 hc1 N hN b hbpos hb0
  have hDR : ∀ v ∈ rt.I, 0 < rt.dR v := rt.dR_pos_of_admissible hadm
  refine ⟨a, δ', ha0, hδ'0, hδ't, ?_⟩
  intro j
  let B := S.B (f j)
  let hposj := S.hposAt (f j)
  let hEj := S.hEAt (f j)
  let Kj := Kfun (f j)
  let hj := h (f j)
  let δj := δ (f j)
  let hphasej := hphase (f j)
  let hnj := S.hnAt (f j)
  let K' : (J : Finset V) → RootKernel (U := S.W (f j)) rt J :=
    fun J => rt.newRootKernelMarginal B hposj hnj D J Kj
  have hC : ∀ (J : Finset V) (hJ : J ∈ rt.components Dstar),
      (rt.innerPhaseLaw B hposj hEj Dstar K').map (rt.localCoordSample hJ) =
      (rt.extendedLaw B hposj hEj D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB
        r1 r2 hnj).map (rt.localCoordExt Uset yI hJ) := by
    intro J hJ
    exact rt.innerPhaseLaw_localCoord_extendedLaw_newRootKernelMarginal B hposj hEj
      D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD hDR hyIn
      hr1 hr2 J hJ
  have hDphase : (rt.innerPhaseLaw B hposj hEj Dstar K').map
        (rt.phaseCoords Dstar (hDstarD.trans hDI)) =
      (rt.extendedLaw B hposj hEj D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB
        r1 r2 hnj).map
        (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
          rt.phaseCoords Dstar (hDstarD.trans hDI) s.1) := by
    exact rt.innerPhaseLaw_map_phaseCoords_eq_extendedLaw_newRootKernelMarginal B hposj
      hEj D hDI Kj hj δj τ c0 hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD hDR
      hyIn hr1 hr2
  exact rt.acceptedNewPhase_isPhase_of_support_event B hposj hEj D hDI Kj hj δj τ c0
    hphasej hU uI yI huU hyB r1 r2 h12 hnj hDstarD (gstar j) ε K' hC hDphase
    (δ' j) a (b j) c1 (hδ'0 j) ha0 hc1
    (by simpa [B, hposj, hEj, Kj, hj, δj, hphasej, hnj] using hpos j)
    (by
      intro v hv q
      exact hunsel j v hv q)
    (hsmall j)

end LeafRootedTree

end LeafCondition
