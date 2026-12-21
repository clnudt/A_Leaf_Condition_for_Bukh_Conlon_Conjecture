import LeafCondition.PhaseMaximalSet
import LeafCondition.PhaseAcceptedLaw

/-! # Maximal admissible sets under the acceptance law

The maximal-set argument for the acceptance law and the acceptance event.  This
is the form matching the paper's Lemma 4.1 / Lemma 3.11, where the event
`H = A ∩ {X_{D'} = g}` is measured by the acceptance law.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 3000000 in
/-- The maximal-set theorem under the acceptance law, taking as a hypothesis the
uniform positive lower bound of the acceptance event under that law. -/
theorem exists_subsequence_maximal_unselected_accepted {k : ℕ} {κ lam : ℝ}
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
    (hZ : ∀ n : ℕ, 0 < rt.totalAcceptedMass (S.B n) (S.hposAt n) (S.hEAt n) D
      hDI (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2
      (S.hnAt n))
    (hA : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
        (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
        (hZ n)).prob
        (rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n)
          (h n) τ ε hU uI yI huU hyB)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤
          (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
            (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
            huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
            (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D
              hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
              Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.acceptedLaw (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j)) D hDI
                (Kfun (f j)) (h (f j)) (δ (f j)) τ c0 (hphase (f j)) hU uI yI
                huU hyB r1 r2 (S.hnAt (f j)) (hZ (f j))).prob
                (rt.acceptanceEvent (S.B (f j)) (S.hposAt (f j)) (S.hEAt (f j))
                  D hDI (Kfun (f j)) (h (f j)) τ ε hU uI yI huU hyB ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                  Finset.univ.filter (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  simpa using exists_subsequence_maximal_unselected_for (S := S)
    (α := fun n : ℕ => rt.ExtSample (S.W n) Uset yI)
    (π := fun n (s : rt.ExtSample (S.W n) Uset yI) => s.1)
    (μ := fun n : ℕ => rt.acceptedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0 (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)
      (hZ n))
    (A := fun n : ℕ => rt.acceptanceEvent (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) τ ε hU uI yI huU hyB)
    hA

end LeafRootedTree

end LeafCondition
