import LeafCondition.PhaseAcceptedAutoForIn
import LeafCondition.PhaseAcceptedBranch
import LeafCondition.PhaseAcceptedUnselectedCombine

/-! # Accepted successor phase step

Packages the accepted maximal-set theorem inside `D`, the total accepted mass
lower bound, the accepted pending/old-component unselected combination, and the
accepted selected/no-pair branch assemblies.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

def AcceptedSelectedSuccessors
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
      let h' := rt.acceptedLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
        (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
        (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H (δ' j)
      rt.IsPhase (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar
        (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2)

def AcceptedNoPairSuccessors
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
      let h' := rt.acceptedLocalWeightTrunc (S.B (f j)) (S.hposAt (f j))
        (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
        (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) Dstar H (δ' j)
      rt.IsPhase (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) Dstar
        (hDstarD.trans hDI) K' h' (δ' j) a (c1 / 2)

set_option maxHeartbeats 3000000 in
theorem exists_successor_phase_of_old_bound_accepted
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
      ∀ v : ↥rt.I, v.1 ∉ D → ∀ q : (↥rt.R → S.W n) → S.W n,
        rt.acceptedAtomMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
            (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
            (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
              (Kfun n) (h n) τ ε hU uI yI huU hyB) v q ≤ ε')
    (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 < b k)
    (hb0 : Filter.Tendsto b Filter.atTop (𝓝 0)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
            r1 r2 (S.hnAt (f j))).expect
            (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j))
              (h (f j)) yI
              (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
                (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)))) ∧
        ((yI.1 ∉ Dstar →
            rt.AcceptedSelectedSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 ε f Dstar hDstarD gstar c1) ∧
          (yI.1 ∈ Dstar →
            rt.AcceptedNoPairSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 ε f Dstar hDstarD gstar c1)) := by
  classical
  let hZ : ∀ n : ℕ, 0 < rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D
      hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n) :=
    fun n => rt.totalAcceptedMass_pos_of_phase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 h12 (S.hnAt n)
      ε hε hc02
  obtain ⟨L, hLpos, f0, hf0, hle0, Dstar, hDstarD, gstar0, c1law, hc1law, hZlow0,
    hposLaw, hpendLaw⟩ :=
    rt.exists_subsequence_maximal_unselected_accepted_auto_for_in S hlam hκ D hDI
      Kfun h δ τ c0 hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 hZ
  have hpend : ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar →
      ∀ ε' : ℝ, 0 < ε' → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n)) D hDI
              (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n)) hU uI yI
              huU hyB r1 r2 (S.hnAt (f0 n))
              (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n)) D hDI
                (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar0 n)) v q ≤ ε' := by
    intro v hvD hvnot ε' hε'
    obtain ⟨j0, hj0⟩ := hpendLaw v hvD hvnot ε' hε'
    refine ⟨j0, fun n hn q => ?_⟩
    have hLaw := hj0 n hn q
    exact rt.acceptedAtomMass_le_of_acceptedLaw_le (S.B (f0 n)) (S.hposAt (f0 n))
      (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
      hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
      (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n)) D hDI
        (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
        (Dstar := Dstar) (hDstarD.trans hDI) (gstar0 n)) v q (hZ (f0 n))
      (by simpa [supportEvent] using hLaw)
  obtain ⟨g, hg, hgle, hcomb⟩ :=
    rt.exists_subsequence_combined_unselected_accepted S D hDI Kfun h δ τ c0 hphase
      hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f0 hf0 hle0 Dstar hDstarD
      gstar0 b hbpos hpend hOld
  let f : ℕ → ℕ := fun j => f0 (g j)
  let gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)) :=
    fun j => gstar0 (g j)
  let c1 : ℝ := L * c1law
  have hf : StrictMono f := hf0.comp hg
  have hfle : ∀ j : ℕ, j ≤ f j := fun j => le_trans (hgle j) (hle0 (g j))
  have hc1 : 0 < c1 := mul_pos hLpos hc1law
  have hpos : ∀ j : ℕ, c1 ≤
      (rt.extendedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
        r1 r2 (S.hnAt (f j))).expect
        (rt.acceptedWeight (S.B (f j)) (S.hposAt (f j)) D hDI (Kfun (f j))
          (h (f j)) yI
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j))) := by
    intro j
    have hLaw : c1law ≤
        (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
          r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
          (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) := by
      simpa [gstar, f, supportEvent] using hposLaw (g j)
    have h := rt.acceptedMass_ge_of_acceptedLaw_ge (S.B (f j)) (S.hposAt (f j))
      (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j))
      hU uI yI huU hyB r1 r2 (S.hnAt (f j))
      (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
        (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
        (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) (hZ (f j))
      (le_of_lt hc1law) (by simpa [gstar, f] using hZlow0 (g j)) hLaw
    simpa [c1, f, gstar, mul_comm] using h
  have hunsel : ∀ j : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        rt.acceptedAtomMass (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI huU hyB
            r1 r2 (S.hnAt (f j))
            (rt.supportEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
              (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar j)) v q ≤ b j := by
    intro j v hv q
    simpa [f, gstar] using hcomb j v hv q
  refine ⟨f, hf, hfle, Dstar, hDstarD, gstar, c1, hc1, hpos, ?_⟩
  constructor
  · intro hyOut
    show rt.AcceptedSelectedSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 ε f Dstar hDstarD gstar c1
    exact rt.exists_phase_sequence_selected_accepted hadm S D hDI Kfun h δ τ c0
      hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f hf hfle Dstar
      hDstarD gstar c1 hc1 hpos b hbpos hb0 hunsel hyOut
  · intro hyIn
    show rt.AcceptedNoPairSuccessors S D hDI Kfun h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 ε f Dstar hDstarD gstar c1
    exact rt.exists_phase_sequence_noPair_accepted hadm S D hDI Kfun h δ τ c0
      hphase hδ hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 ε hε hc02 f hf hfle Dstar
      hDstarD gstar c1 hc1 hpos b hbpos hb0 hunsel hyIn

end LeafRootedTree

end LeafCondition
