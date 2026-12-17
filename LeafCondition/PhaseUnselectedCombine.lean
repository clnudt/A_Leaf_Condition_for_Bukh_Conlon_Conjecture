import LeafCondition.PhaseSupportMaximalIn
import LeafCondition.PhaseSupportSequence

/-! # Combining the pending and old-component unselected bounds

The maximal-set theorem inside `D` gives the unselected bound for `v ∈ D \ Dstar`;
the component-recovery bound covers `v ∉ D`.  This file diagonally combines the
two eventual bounds into a single uniform bound for all `v ∉ Dstar` along a
further subsequence.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 2000000 in
lemma exists_subsequence_combined_unselected {k : ℕ} {κ lam : ℝ}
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
    (f0 : ℕ → ℕ) (hf0 : StrictMono f0) (hle0 : ∀ j : ℕ, j ≤ f0 j)
    (Dstar : Finset V) (hDstarD : Dstar ⊆ D)
    (gstar : ∀ j : ℕ, (↥rt.R → S.W (f0 j)) → (↥Dstar → S.W (f0 j)))
    (b : ℕ → ℝ) (hbpos : ∀ k : ℕ, 0 < b k)
    (hpend : ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar →
      ∀ ε' : ℝ, 0 < ε' → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f0 n)).prob
            (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ ε')
    (hOld : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ v : ↥rt.I, v.1 ∉ D →
        ∀ q : (↥rt.R → S.W n) → S.W n,
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 n).prob
            (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
              (Kfun n) (h n) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W n) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ ε') :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ j : ℕ, j ≤ g j) ∧
      ∀ k : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
        ∀ q : (↥rt.R → S.W (f0 (g k))) → S.W (f0 (g k)),
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f0 (g k))).prob
            (rt.supportEvent (S.B (f0 (g k))) (S.hposAt (f0 (g k)))
              (S.hEAt (f0 (g k))) D hDI (Kfun (f0 (g k))) (h (f0 (g k)))
              τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar (g k)) ∩
              Finset.univ.filter
                (fun s : rt.ExtSample (S.W (f0 (g k))) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ b k := by
  classical
  let P : ℕ → ℕ → Prop := fun n k =>
    ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k
  have hP : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k := by
    intro k
    let VsD : Finset ↥rt.I :=
      Finset.univ.filter (fun v : ↥rt.I => v.1 ∈ D ∧ v.1 ∉ Dstar)
    have hV : ∀ v ∈ VsD, ∀ᶠ n in Filter.atTop,
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 (f0 n)).prob
            (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                s.1 ∈ xvEvent rt v q)) ≤ b k := by
      intro v hv
      have hvD : v.1 ∈ D := (Finset.mem_filter.mp hv).2.1
      have hvnot : v.1 ∉ Dstar := (Finset.mem_filter.mp hv).2.2
      obtain ⟨n0, hn0⟩ := hpend v hvD hvnot (b k) (hbpos k)
      exact Filter.eventually_atTop.mpr ⟨n0, fun n hn q => hn0 n hn q⟩
    have hpend' := eventually_forall_of_eventually VsD
      (fun v n => ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)).prob
          (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ b k) hV
    have holdAt : ∀ᶠ n in Filter.atTop,
        ∀ v : ↥rt.I, v.1 ∉ D →
          ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
            (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 (f0 n)).prob
              (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n))
                (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI
                huU hyB ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ b k := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hOld (b k) (hbpos k))
      exact Filter.eventually_atTop.mpr
        ⟨N, fun n hn v hv q => hN (f0 n) (le_trans hn (hle0 n)) v hv q⟩
    have holdSupport : ∀ᶠ n in Filter.atTop,
        ∀ v : ↥rt.I, v.1 ∉ D →
          ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
            (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
              r1 r2 (f0 n)).prob
              (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ b k := by
      filter_upwards [holdAt] with n hn
      intro v hv q
      have hsub : (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n))
            (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ⊆
          (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f0 n)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) := by
        intro s hs
        have hs1 := (Finset.mem_inter.mp hs).1
        have hs2 := (Finset.mem_inter.mp hs).2
        have hsAcc := (Finset.mem_inter.mp hs1).1
        exact Finset.mem_inter.mpr ⟨hsAcc, hs2⟩
      exact (FinProb.prob_mono
        (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 (f0 n)) hsub).trans (hn v hv q)
    filter_upwards [hpend', holdSupport] with n hpn hon
    intro v hvnot q
    by_cases hvD : v.1 ∈ D
    · exact hpn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvnot⟩) q
    · exact hon v hvD q
  obtain ⟨g, hg, hgle, hgP⟩ := exists_subsequence_of_forall_eventually hP
  exact ⟨g, hg, hgle, fun k v hv q => hgP k v hv q⟩

end LeafRootedTree

end LeafCondition
