import LeafCondition.PhaseSupportSequence
import LeafCondition.PhaseSupportStep
import LeafCondition.PhaseSupportStepNoPair

/-! # Sequence-level phase assembly (selected branch)

This packages the uniform diagonal control, the explicit parameter choice, and
the selected-branch support-event phase step into a sequence of successor
phases.  The subset hypothesis `Dstar ⊆ D` is the only component-recovery input
still needed outside this file.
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
theorem exists_phase_sequence_selected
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
    (Dstar : Finset V) (hDstarI : Dstar ⊆ rt.I) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 (f j)).prob
        (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
          hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
          Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
            s.1 ∈ xAssignEvent rt Dstar hDstarI (gstar j))))
    (b : ℕ → ℝ) (hbpos : ∀ j : ℕ, 0 < b j)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f j)).prob
          (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstarI (gstar j)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b j)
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
        let p' := rt.innerPhaseLaw (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) Dstar K'
        let h' := rt.newLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
          (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H p' (δ' j)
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
  refine ⟨a, δ', ha0, hδ'0, hδ't, ?_⟩
  intro j
  have hHge : c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).prob
        (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) := by
    simpa only [supportEvent, phaseExtendedLawAt] using hpos j
  have hUnselV : ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
          r1 r2 (S.hnAt (f j))).prob
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1.1 v = q s.1.2)) ≤ b j := by
    intro v hv q
    have h := hunsel j v hv q
    simpa only [supportEvent, xvEvent, phaseExtendedLawAt, Finset.mem_filter,
      Finset.mem_univ, true_and, and_assoc] using h
  exact rt.newPhase_isPhase_of_support_event hadm (S.B (f j)) (S.hposAt (f j))
    (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j))
    hU uI yI huU hyB r1 r2 h12 (S.hnAt (f j)) hDstarD (J0 := J0) hUsubJ0 hyJ0 hr1 hr2
    ε (gstar j) (δ' j) a (b j) c1 (hδ'0 j) ha0 hc1 hHge hUnselV
    (hsmall j)

set_option maxHeartbeats 3000000 in
theorem exists_phase_sequence_noPair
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
    (Dstar : Finset V) (hDstarI : Dstar ⊆ rt.I) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) (hc1 : 0 < c1)
    (hpos : ∀ j : ℕ, c1 ≤
      (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 (f j)).prob
        (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
          hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
          Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
            s.1 ∈ xAssignEvent rt Dstar hDstarI (gstar j))))
    (b : ℕ → ℝ) (hbpos : ∀ j : ℕ, 0 < b j)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0))
    (hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f j)).prob
          (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstarI (gstar j)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b j)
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
        let p' := rt.innerPhaseLaw (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) Dstar K'
        let h' := rt.newLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
          (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H p' (δ' j)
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
  refine ⟨a, δ', ha0, hδ'0, hδ't, ?_⟩
  intro j
  have hHge : c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).prob
        (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) := by
    simpa only [supportEvent, phaseExtendedLawAt] using hpos j
  have hUnselV : ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
          r1 r2 (S.hnAt (f j))).prob
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1.1 v = q s.1.2)) ≤ b j := by
    intro v hv q
    have h := hunsel j v hv q
    simpa only [supportEvent, xvEvent, phaseExtendedLawAt, Finset.mem_filter,
      Finset.mem_univ, true_and, and_assoc] using h
  exact rt.newPhase_isPhase_of_support_event_noPair hadm (S.B (f j))
    (S.hposAt (f j)) (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j))
    τ c0 (hphase (f j)) hU uI yI huU hyB r1 r2 h12 (S.hnAt (f j)) hDstarD hr1 hr2
    ε (gstar j) (δ' j) a (b j) c1 (hδ'0 j) ha0 hc1 hyIn hHge hUnselV
    (hsmall j)

end LeafRootedTree

end LeafCondition
