import LeafCondition.PhaseAcceptedMassLaw
import LeafCondition.PhaseUnselectedCombine

/-! # Combining the accepted pending and old-component unselected bounds

The accepted maximal-set theorem gives the unselected bound for
\(v\in D\setminus D^*\); an accepted old-component bound covers \(v\notin D\).
This file combines them along a further subsequence, in the unnormalized
accepted-measure form used by the accepted phase step.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def acceptedAtomMass
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI)) (v : ↥rt.I)
    (q : (↥rt.R → U) → U) : ℝ :=
  (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
    (fun s : rt.ExtSample U Uset yI =>
      rt.acceptedWeight B hpos D hDI K h yI H s *
        (if s.1 ∈ xvEvent rt v q then 1 else 0))

lemma acceptedAtomMass_mono
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    {H1 H2 : Finset (rt.ExtSample U Uset yI)} (hsub : H1 ⊆ H2)
    (v : ↥rt.I) (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn H1 v q
      ≤ rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn H2 v q := by
  classical
  unfold acceptedAtomMass
  apply FinProb.expect_mono
  intro s
  have hw : rt.acceptedWeight B hpos D hDI K h yI H1 s ≤
      rt.acceptedWeight B hpos D hDI K h yI H2 s := by
    unfold acceptedWeight
    apply mul_le_mul_of_nonneg_right _ (rt.acceptanceProduct_nonneg B hpos D hDI K h
      hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) s.1)
    by_cases h1 : s ∈ H1
    · have h2 : s ∈ H2 := hsub h1
      simp [h1, h2]
    · simp [h1]
      split_ifs <;> norm_num
  have hind : (0 : ℝ) ≤ (if s.1 ∈ xvEvent rt v q then 1 else 0) := by
    split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right hw hind

lemma acceptedAtomMass_eq_acceptedMass_inter
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI)) (v : ↥rt.I)
    (q : (↥rt.R → U) → U) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn H v q =
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI
          (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
            s.1 ∈ xvEvent rt v q))) := by
  classical
  unfold acceptedAtomMass
  apply Finset.sum_congr rfl
  intro s _
  unfold acceptedWeight
  by_cases hs : s ∈ H <;> by_cases ha : s.1 ∈ xvEvent rt v q <;> simp [hs, ha]

lemma acceptedAtomMass_le_of_acceptedLaw_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI)) (v : ↥rt.I)
    (q : (↥rt.R → U) → U)
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    {c : ℝ}
    (hLaw : (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn hZ).prob
        (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI =>
          s.1 ∈ xvEvent rt v q)) ≤ c) :
    rt.acceptedAtomMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn
      H v q ≤ c := by
  rw [rt.acceptedAtomMass_eq_acceptedMass_inter B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn H v q]
  exact rt.acceptedMass_le_of_acceptedLaw_le B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
    (H ∩ Finset.univ.filter (fun s : rt.ExtSample U Uset yI => s.1 ∈ xvEvent rt v q))
    hZ hLaw

set_option maxHeartbeats 3000000 in
lemma exists_subsequence_combined_unselected_accepted
    {k : ℕ} {κ lam : ℝ}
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
          rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
              hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
              (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)) v q ≤ ε')
    (hOld : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ v : ↥rt.I, v.1 ∉ D → ∀ q : (↥rt.R → S.W n) → S.W n,
        rt.acceptedAtomMass (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
            (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
            (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
              (Kfun n) (h n) τ ε hU uI yI huU hyB) v q ≤ ε') :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ j : ℕ, j ≤ g j) ∧
      ∀ k : ℕ, ∀ v : ↥rt.I, v.1 ∉ Dstar →
        ∀ q : (↥rt.R → S.W (f0 (g k))) → S.W (f0 (g k)),
          rt.acceptedAtomMass (S.B (f0 (g k))) (S.hposAt (f0 (g k)))
              (S.hEAt (f0 (g k))) D hDI (Kfun (f0 (g k))) (h (f0 (g k)))
              (δ (f0 (g k))) τ c0 (hphase (f0 (g k))) hU uI yI huU hyB
              r1 r2 (S.hnAt (f0 (g k)))
              (rt.supportEvent (S.B (f0 (g k))) (S.hposAt (f0 (g k)))
                (S.hEAt (f0 (g k))) D hDI (Kfun (f0 (g k))) (h (f0 (g k)))
                τ ε hU uI yI huU hyB (Dstar := Dstar) (hDstarD.trans hDI)
                (gstar (g k))) v q ≤ b k := by
  classical
  let P : ℕ → ℕ → Prop := fun n k =>
    ∀ v : ↥rt.I, v.1 ∉ Dstar →
      ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
            hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
            (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)) v q ≤ b k
  have hP : ∀ k : ℕ, ∀ᶠ n in Filter.atTop, P n k := by
    intro k
    let VsD : Finset ↥rt.I :=
      Finset.univ.filter (fun v : ↥rt.I => v.1 ∈ D ∧ v.1 ∉ Dstar)
    have hV : ∀ v ∈ VsD, ∀ᶠ n in Filter.atTop,
        ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
          rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
              hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
              (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
                (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)) v q ≤ b k := by
      intro v hv
      have hvD : v.1 ∈ D := (Finset.mem_filter.mp hv).2.1
      have hvnot : v.1 ∉ Dstar := (Finset.mem_filter.mp hv).2.2
      obtain ⟨n0, hn0⟩ := hpend v hvD hvnot (b k) (hbpos k)
      exact Filter.eventually_atTop.mpr ⟨n0, fun n hn q => hn0 n hn q⟩
    have hpend' := eventually_forall_of_eventually VsD
      (fun v n => ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
        rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
            hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
            (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
              D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
              (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)) v q ≤ b k) hV
    have holdAt : ∀ᶠ n in Filter.atTop,
        ∀ v : ↥rt.I, v.1 ∉ D →
          ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
            rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
                hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
                (rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n))
                  (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI
                  huU hyB) v q ≤ b k := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hOld (b k) (hbpos k))
      exact Filter.eventually_atTop.mpr
        ⟨N, fun n hn v hv q => hN (f0 n) (le_trans hn (hle0 n)) v hv q⟩
    have holdSupport : ∀ᶠ n in Filter.atTop,
        ∀ v : ↥rt.I, v.1 ∉ D →
          ∀ q : (↥rt.R → S.W (f0 n)) → S.W (f0 n),
            rt.acceptedAtomMass (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0 (hphase (f0 n))
                hU uI yI huU hyB r1 r2 (S.hnAt (f0 n))
                (rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
                  D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
                  (Dstar := Dstar) (hDstarD.trans hDI) (gstar n)) v q ≤ b k := by
      filter_upwards [holdAt] with n hn
      intro v hv q
      have hsub : rt.supportEvent (S.B (f0 n)) (S.hposAt (f0 n))
            (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB
            (Dstar := Dstar) (hDstarD.trans hDI) (gstar n) ⊆
          rt.acceptanceEvent (S.B (f0 n)) (S.hposAt (f0 n)) (S.hEAt (f0 n))
            D hDI (Kfun (f0 n)) (h (f0 n)) τ ε hU uI yI huU hyB := by
        intro s hs
        have hs1 := (Finset.mem_inter.mp hs).1
        exact hs1
      exact (rt.acceptedAtomMass_mono (S.B (f0 n)) (S.hposAt (f0 n))
        (S.hEAt (f0 n)) D hDI (Kfun (f0 n)) (h (f0 n)) (δ (f0 n)) τ c0
        (hphase (f0 n)) hU uI yI huU hyB r1 r2 (S.hnAt (f0 n)) hsub v q).trans
        (hn v hv q)
    filter_upwards [hpend', holdSupport] with n hpn hon
    intro v hvnot q
    by_cases hvD : v.1 ∈ D
    · exact hpn v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvnot⟩) q
    · exact hon v hvD q
  obtain ⟨g, hg, hgle, hgP⟩ := exists_subsequence_of_forall_eventually hP
  exact ⟨g, hg, hgle, fun k v hv q => hgP k v hv q⟩

end LeafRootedTree

end LeafCondition
