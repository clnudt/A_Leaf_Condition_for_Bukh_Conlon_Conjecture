import LeafCondition.PhaseFactorization
import LeafCondition.PhaseInitialLaw

/-! # Initial component recovery

The `D = I` case of the component-recovery bound: the accepted mass of a
prediction event on the whole inner set is bounded by the initial tree-hom law
prediction bound.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 1500000 in
/-- The accepted mass of `{X_I = g(W)}` at the initial phase is at most the
initial tree-hom prediction bound. -/
lemma initialAcceptedPrediction_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE rt.I (Finset.Subset.refl rt.I) K h δ τ c0)
    (l : ↥rt.I ⊕ ↥(rt.Rset (rt.I \ rt.I)) → U)
    {κ : ℝ} (hNr : B.IsNearRegular κ) (hn : 0 < B.n) (hκ1 : 1 ≤ κ)
    (hcard : 2 ≤ Fintype.card V)
    (g : (↥rt.R → U) → (↥rt.I → U)) :
    rt.acceptedMass B hpos hE rt.I (Finset.Subset.refl rt.I) K h l
        (rt.phaseFiber rt.I (Finset.Subset.refl rt.I) l ∩
          rt.initialPredictionEvent g) ≤
      2 * (κ : ℝ) ^ (Fintype.card V : ℝ) /
        ((B.n : ℝ) ^ (rt.m : ℝ) * (B.p : ℝ) ^ (rt.eT : ℝ)) := by
  classical
  let I : Finset V := rt.I
  let hI : I ⊆ rt.I := Finset.Subset.refl rt.I
  let P := rt.innerPhaseLaw B hpos hE rt.I K
  let S := rt.phaseFiber rt.I (Finset.Subset.refl rt.I) l ∩
    rt.initialPredictionEvent g
  have hle : rt.acceptedMass B hpos hE rt.I (Finset.Subset.refl rt.I) K h l S ≤
      P.prob S := by
    have hprob : P.prob S = ∑ ω ∈ S, P.mass ω := rfl
    rw [hprob]
    change (∑ ω ∈ S, P.mass ω *
        rt.acceptanceProduct B hpos rt.I (Finset.Subset.refl rt.I) K h l ω) ≤
      ∑ ω ∈ S, P.mass ω
    apply Finset.sum_le_sum
    intro ω _
    have hle1 := rt.acceptanceProduct_le_one (D := rt.I)
      (hDI := Finset.Subset.refl rt.I) B hpos K h hphase.2.2.2.1 l ω
    calc
      P.mass ω * rt.acceptanceProduct B hpos rt.I (Finset.Subset.refl rt.I) K h l ω
          ≤ P.mass ω * 1 :=
            mul_le_mul_of_nonneg_left hle1 (FinProb.mass_nonneg P ω)
      _ = P.mass ω := by ring
  have hmono : P.prob S ≤ P.prob (rt.initialPredictionEvent g) :=
    FinProb.prob_mono P Finset.inter_subset_right
  have hpred := rt.innerPhaseLaw_predictionEvent_le B hpos hE K hNr hn hκ1 hcard g
  exact hle.trans (hmono.trans hpred)

end LeafRootedTree

end LeafCondition
