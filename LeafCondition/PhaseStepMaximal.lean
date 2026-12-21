import LeafCondition.PhaseMaximalSet
import LeafCondition.PhaseResampling

/-! # Maximal admissible sets for the extended phase law

This file instantiates the generic maximal-set argument to the extended law of a
phase sequence, with the global-embedding event.  It is a component of the
phase-step argument (Lemma 4.2).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

/-- The extended law of a phase sequence at host `n`. -/
noncomputable def phaseExtendedLawAt {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (n : ℕ) :
    FinProb (rt.ExtSample (S.W n) Uset yI) :=
  rt.extendedLaw (S.B n) (S.hposAt n) (S.hEAt n) D hDI (Kfun n) (h n) (δ n) τ c0
    (hphase n) hU uI yI huU hyB r1 r2 (S.hnAt n)

/-- The global-embedding event on the extended sample at host `n`. -/
noncomputable def phaseEmbeddingEvent {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (Uset : Finset V) (yI : ↥rt.I) (n : ℕ) :
    Finset (rt.ExtSample (S.W n) Uset yI) := by
  classical
  exact Finset.univ.filter (fun s : rt.ExtSample (S.W n) Uset yI =>
    rt.IsGlobalEmbedding (S.B n) s.1)

set_option maxHeartbeats 1000000 in
/-- The maximal-set argument for the extended phase law: assuming a uniform
positive lower bound for the global-embedding event infinitely often, we get a
subsequence, a maximal admissible set `Dstar` in `I`, predictors `gstar`, and
`c1 > 0` such that the global-embedding-and-coordinate event has probability at
least `c1`, and the unselected condition holds eventually for every vertex
outside `Dstar`. -/
theorem exists_subsequence_maximal_unselected_extended {k : ℕ} {κ lam : ℝ}
    (S : CounterexampleSequence.{u} rt k κ lam)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (Kfun : ∀ n : ℕ, (J : Finset V) → RootKernel (U := S.W n) rt J)
    (h : ∀ n : ℕ, rt.PhaseWeights (S.W n))
    (δ : ℕ → ℝ) (τ c0 : ℝ)
    (hphase : ∀ n : ℕ, rt.IsPhase (S.B n) (S.hposAt n) (S.hEAt n) D hDI
      (Kfun n) (h n) (δ n) τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D))
    (hA : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ n0 : ℕ, ∃ n : ℕ, n0 ≤ n ∧
      ε0 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 n).prob (rt.phaseEmbeddingEvent S Uset yI n)) :
    ∃ (f : ℕ → ℕ), StrictMono f ∧ (∀ j, j ≤ f j) ∧
      ∃ (Dstar : Finset V) (hDstar : Dstar ⊆ rt.I)
        (gstar : ∀ j : ℕ, (↥rt.R → S.W (f j)) → (↥Dstar → S.W (f j)))
        (c1 : ℝ), 0 < c1 ∧
        (∀ j : ℕ, c1 ≤ (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
            huU hyB r1 r2 (f j)).prob
          (rt.phaseEmbeddingEvent S Uset yI (f j) ∩ Finset.univ.filter
            (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
              s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)))) ∧
        ∀ v : ↥rt.I, v.1 ∉ Dstar → ∀ ε' : ℝ, 0 < ε' →
          ∃ j0 : ℕ, ∀ j : ℕ, j0 ≤ j →
            ∀ q : (↥rt.R → S.W (f j)) → S.W (f j),
              (rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
                  huU hyB r1 r2 (f j)).prob
                (rt.phaseEmbeddingEvent S Uset yI (f j) ∩ Finset.univ.filter
                  (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                    s.1 ∈ xAssignEvent rt Dstar hDstar (gstar j)) ∩
                  Finset.univ.filter
                    (fun s : rt.ExtSample (S.W (f j)) Uset yI =>
                      s.1 ∈ xvEvent rt v q)) ≤ ε' := by
  classical
  exact exists_subsequence_maximal_unselected_for (S := S)
    (α := fun n : ℕ => rt.ExtSample (S.W n) Uset yI)
    (π := fun n (s : rt.ExtSample (S.W n) Uset yI) => s.1)
    (μ := fun n : ℕ => rt.phaseExtendedLawAt S D hDI Kfun h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 n)
    (A := fun n : ℕ => rt.phaseEmbeddingEvent S Uset yI n)
    hA

end LeafRootedTree

end LeafCondition
