import LeafCondition.PhaseAcceptedMaximal
import LeafCondition.PhaseAcceptedStep
import LeafCondition.PhaseStepLimits

/-! # The acceptance law along a counterexample sequence

This file packages the normalized acceptance law at each host (with positivity
discharged) and proves the accepted-law maximal-set theorem without the `hZ`
and `hA` hypotheses, using the collision-bracket asymptotics.
-/

namespace LeafCondition

open Finset
open scoped BigOperators
open scoped Topology

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

noncomputable def acceptedLawAt {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (h12 : r1 ≠ r2)
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε) (n : ℕ) :
    FinProb (rt.ExtSample (S.W n) Uset yI) :=
  rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n)
    (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
    (rt.totalAcceptedMass_pos_of_phase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 h12
      (S.hnAt n) ε hε hc02)

set_option maxHeartbeats 3000000 in
/-- The accepted-law maximal-set theorem with all analytic hypotheses
discharged: along a counterexample sequence with a phase sequence and a
comparison parameter `ε ∈ (0, c0/2)`, the acceptance event has a uniform
positive acceptance-law lower bound, and the maximal admissible set can be
chosen on a subsequence. -/
theorem exists_subsequence_maximal_unselected_accepted_auto {k : ℕ} {κ lam : ℝ}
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
    (ε : ℝ) (hε : 0 < ε) (hc02 : 0 < c0 - 2 * ε) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.acceptedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 h12 ε hε hc02 (f j)).prob
            (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.acceptedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
                r1 r2 h12 ε hε hc02 (f j)).prob
                (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
                  D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  let s : ℕ := Fintype.card (↥(rt.components D))
  let L : ℝ := ε * ((c0 - 2 * ε) * τ ^ s)
  have hLpos : 0 < L := by
    have hτ : 0 < τ := (hphase 0).1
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
    ((hphase 0).1) hκ hδ (fun n => S.avgDegree_ge hlam n)
    (A := A) (B := B) (C := C) hA0 hB0 hC0
    (L := L / 2) (by linarith)
  have hColl' : ∀ᶠ n : ℕ in Filter.atTop,
      rt.phaseCollisionBracketAt S D δ τ n < L / 2 := by
    filter_upwards [hColl] with n hn
    exact hn
  have hAcc : ∀ᶠ n : ℕ in Filter.atTop,
      L / 2 ≤ (rt.acceptedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 h12 ε hε hc02 n).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    filter_upwards [hColl'] with n hn
    have hZ := rt.totalAcceptedMass_pos_of_phase (S.B n) (S.hposAt n) (S.hEAt n)
      D hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 h12
      (S.hnAt n) ε hε hc02
    have h := rt.acceptedLaw_acceptanceEvent_ge_of_collision S D hDI Kfun h δ τ
      c0 hphase hU uI yI huU hyB r1 r2 h12 huy hr1 hr2 n ε hε hc02 hZ hn
    simpa only [acceptedLawAt, s, L] using h
  have hZfun : ∀ n : ℕ, 0 < rt.totalAcceptedMass (S.B n) (S.hposAt n)
      (S.hEAt n) D hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB
      r1 r2 (S.hnAt n) := fun n =>
    rt.totalAcceptedMass_pos_of_phase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 h12
      (S.hnAt n) ε hε hc02
  have hA : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
        (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        (hZfun n)).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB) := by
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hAcc
    refine ⟨L / 2, by linarith, fun n1 => ⟨max n0 n1, le_max_right _ _, ?_⟩⟩
    have h := hn0 (max n0 n1) (le_max_left _ _)
    simpa only [acceptedLawAt, hZfun] using h
  simpa only [acceptedLawAt, hZfun] using
    rt.exists_subsequence_maximal_unselected_accepted S D hDI Kfun h δ τ c0
      hphase hU uI yI huU hyB r1 r2 ε hZfun hA

end LeafRootedTree

end LeafCondition
