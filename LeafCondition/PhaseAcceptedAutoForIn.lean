import LeafCondition.PhaseAcceptedAuto
import LeafCondition.PhaseAcceptedMaximalIn

/-! # Accepted maximal-set theorem inside `D`, with the uniform mass lower bound

This is the accepted-law maximal-set theorem for the unselected bound on
\(D\setminus D^*\) together with a uniform positive lower bound `L` for
`totalAcceptedMass` along the subsequence.  The lower bound comes from the
lifted accepted mass and the collision bracket bound, as in
`PhaseAcceptedAuto`.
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
theorem exists_subsequence_maximal_unselected_accepted_auto_for_in
    {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (hlam : 1 < lam) (hκ : 0 < κ)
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
    (hZ : ∀ n : ℕ, 0 < rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D
      hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)) :
    ∃ (L : ℝ), 0 < L ∧ ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j : ℕ, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ D)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, L ≤ rt.totalAcceptedMass (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
          (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j))) ∧
        (∀ j : ℕ, c1 ≤
          (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
            huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
            (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                s.1 ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j)))) ∧
        (∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
            (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
              huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
              (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j))
                (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                  s.1 ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j)) ∩
                Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                  s.1 ∈ xvEvent rt v q)) ≤ ε') := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L0 : ℝ := ε * ((c0 - 2 * ε) * τ ^ s) / 2
  have hτ : 0 < τ := (hphase 0).1
  have hL0 : 0 < L0 := by
    have hpow : 0 < τ ^ s := pow_pos hτ s
    positivity
  let A : ℝ := (Fintype.card (rt.PairIndex D) : ℝ) +
    (Fintype.card (rt.OldLIndex D) : ℝ)
  let B : ℝ := (Fintype.card (rt.NewRootLIndex D) : ℝ) +
    ((rt.Rset D).card : ℝ) * ((rt.I \ D).card : ℝ) +
    (Fintype.card (rt.NewRootPairIndex D) : ℝ)
  let C : ℝ := 2 * (Fintype.card V : ℝ) + 1
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    apply add_nonneg
    · apply add_nonneg
      · exact Nat.cast_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hColl := eventually_collision_bracket_lt (δ := δ)
    (d := fun n => (S.B n).avgDegree) (τ := τ) (κ := κ)
    hτ hκ hδ (fun n => S.avgDegree_ge hlam n)
    (A := A) (B := B) (C := C) hA0 hB0 hC0
    (L := L0) hL0
  have hColl' : ∀ᶠ n : ℕ in Filter.atTop,
      rt.phaseCollisionBracketAt S D δ τ n < L0 := by
    filter_upwards [hColl] with n hn
    exact hn
  have hAcc : ∀ᶠ n : ℕ in Filter.atTop,
      L0 ≤ (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI
        (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
        (S.hnAt n) (hZ n)).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    filter_upwards [hColl'] with n hn
    have h' := rt.acceptedLaw_acceptanceEvent_ge_of_collision S D hDI Kfun h δ τ
      c0 hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 (hZ n) hn
    simpa [L0, s] using h'
  have hA : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
        (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        (hZ n)).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hAcc
    refine ⟨L0, hL0, fun n1 => ⟨max n0 n1, le_max_right _ _, ?_⟩⟩
    exact hn0 (max n0 n1) (le_max_left _ _)
  obtain ⟨f0, hf0, hle0, Dstar, hDstar, gstar0, c1, hc1, hpos0, hpend0⟩ :=
    rt.exists_subsequence_maximal_unselected_accepted_for_in S D hDI Kfun h
      δ τ c0 hphase hU uI yI huU hyB r1 r2 ε hZ hA
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hColl'
  let f : ℕ → ℕ := fun j => f0 (j + N0)
  let gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)) :=
    fun j => gstar0 (j + N0)
  have hf : StrictMono f := hf0.comp (strictMono_id.add_const N0)
  have hfle : ∀ j : ℕ, j ≤ f j := by
    intro j
    exact le_trans (Nat.le_add_right j N0) (hle0 (j + N0))
  have hpos : ∀ j : ℕ, c1 ≤
      (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
        hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
        huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
        (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
          hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
          Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
            s.1 ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j))) := by
    intro j
    exact hpos0 (j + N0)
  have hpend : ∀ v : ↥rt.I, v.1 ∈ D → v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
      ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j → ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
        (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
          huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
          (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar (hDstar.trans hDI) (gstar j)) ∩
            Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xvEvent rt v q)) ≤ ε' := by
    intro v hvD hvnot ε' hε'
    obtain ⟨j0, hj0⟩ := hpend0 v hvD hvnot ε' hε'
    exact ⟨j0, fun j hj q => hj0 (j + N0) (le_trans hj (Nat.le_add_right j N0)) q⟩
  have hZlow : ∀ j : ℕ, L0 ≤ rt.totalAcceptedMass (S.B (f j)) (S.hposAt (f j))
      (S.hEAt (f j)) D hDI (Kfun (f j)) (h (f j)) (δ (f j)) τ c0
      (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j)) := by
    intro j
    have hcoll := hN0 (f j) (le_trans (Nat.le_add_left N0 j) (hle0 (j + N0)))
    have hlift := rt.liftedAcceptedMass_goodEvent_ge_of_collision S D hDI Kfun h δ τ
      c0 hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 (f j) ε hε hc02 hcoll
    have hle := rt.totalAcceptedMass_ge_liftedAcceptedMass (D := D) (hDI := hDI)
      (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) (Kfun (f j)) (h (f j)) (δ (f j))
      τ c0 (hphase (f j)) hU uI yI huU hyB r1 r2 (S.hnAt (f j))
      ((rt.phaseEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
          (Kfun (f j)) (h (f j)) τ ∩
          rt.goodEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D (Kfun (f j))
            hU yI hyB (h (f j)) τ ε).image (rt.phaseCoords D hDI))
      ((rt.liftedPhaseGoodEvent (D := D) (hDI := hDI) (S.B (f j)) (S.hposAt (f j))
          (S.hEAt (f j)) (Kfun (f j)) hU yI hyB (h (f j)) τ ε ∩
          rt.comparisonEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
            (Kfun (f j)) hU uI yI huU hyB ε) ∩
          rt.embeddingEvent (S.B (f j)) Uset yI)
    exact le_trans hlift hle
  exact ⟨L0, hL0, f, hf, hfle, Dstar, hDstar, gstar, c1, hc1, hZlow, hpos, hpend⟩

end LeafRootedTree

end LeafCondition
