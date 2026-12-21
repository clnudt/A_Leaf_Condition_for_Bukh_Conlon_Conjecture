import LeafCondition.PhaseUnselectedCombine
import LeafCondition.PhaseSequenceAssembly

/-! # Final sequence-level phase step (conditional on the old-component bound)

This packages the maximal-set theorem inside `D`, the diagonal combination of
the pending and old-component unselected bounds, and the two branch sequence
assemblies.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The selected-pair branch successor phase sequence. -/
def SelectedSuccessors
    {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (ε : ℝ)
    (f : ℕ → ℕ) (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) : Prop :=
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
        (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2)

/-- The no-selected-pair branch successor phase sequence. -/
def NoPairSuccessors
    {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (ε : ℝ)
    (f : ℕ → ℕ) (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
    (c1 : ℝ) : Prop :=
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
        (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2)

set_option maxHeartbeats 3000000 in
theorem exists_successor_phase_of_old_bound
    {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 0 < κ) (hadm : rt.IsAdmissible lam)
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
    (hOld : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ v : ↥rt.I, v.1 ∉ D →
        ∀ q : (↥rt.R → S.W n) → S.W n,
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 n).prob
            (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
              (Kfun n) (h n) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W n) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ ε')
    (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 < b k)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f j)).prob
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))) ∧
        ((yI.1 ∉ Dstar →
            rt.SelectedSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 ε f Dstar hDstarD gstar c1) ∧
          (yI.1 ∈ Dstar →
            rt.NoPairSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 ε f Dstar hDstarD gstar c1)) := by
  classical
  obtain ⟨f0, hf0, hle0, Dstar, hDstarD, gstar0, c1, hc1, hpos0, hpend⟩ :=
    rt.exists_subsequence_maximal_unselected_support_for_in S hlam hκ D hDI Kfun h
      δ τ c0 hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02
  obtain ⟨g, hg, hgle, hcomb⟩ :=
    rt.exists_subsequence_combined_unselected S D hDI Kfun h δ τ c0 hphase hδ
      hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f0 hf0 hle0 Dstar hDstarD
      gstar0 b hbpos hpend hOld
  let f : ℕ → ℕ := fun j => f0 (g j)
  let gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)) :=
    fun j => gstar0 (g j)
  have hf : StrictMono f := hf0.comp hg
  have hfle : ∀ j : ℕ, j ≤ f j := fun j => le_trans (hgle j) (hle0 (g j))
  have hpos : ∀ j : ℕ, c1 ≤
      (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 (f j)).prob
        (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
          hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
          (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) := by
    intro j
    exact hpos0 (g j)
  have hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f j)).prob
          (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar (hDstarD.trans hDI) (gstar j)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b j := by
    intro j v hv q
    have h := hcomb j v hv q
    simpa only [supportEvent, and_assoc] using h
  refine ⟨f, hf, hfle, Dstar, hDstarD, gstar, c1, hc1, hpos, ?_⟩
  constructor
  · intro hyOut
    exact rt.exists_phase_sequence_selected hadm S D hDI Kfun h δ τ c0 hphase hδ
      hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f hf hfle Dstar
      (hDstarD.trans hDI) hDstarD gstar c1 hc1 hpos b hbpos hb0 hunsel hyOut
  · intro hyIn
    exact rt.exists_phase_sequence_noPair hadm S D hDI Kfun h δ τ c0 hphase hδ
      hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f hf hfle Dstar
      (hDstarD.trans hDI) hDstarD gstar c1 hc1 hpos b hbpos hb0 hunsel hyIn

end LeafRootedTree

end LeafCondition
