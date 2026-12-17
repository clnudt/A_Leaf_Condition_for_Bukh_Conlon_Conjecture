import LeafCondition.PhaseAcceptedLocalWeight
import LeafCondition.PhaseAcceptedLaw

/-! # From the normalized acceptance law to the accepted mass

The accepted maximal-set theorem is stated for the normalized acceptance law
`acceptedLaw`.  This file relates it back to the accepted mass
\(\EE[1_H\cdot\mathrm{acceptanceProduct}]\) used by the accepted kernel update:
the accepted mass of `H` equals `totalAcceptedMass` times the acceptance-law
probability of `H`.
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 1000000 in
lemma acceptedMass_eq_totalAcceptedMass_mul_acceptedLaw_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI))
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H) =
      rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn *
        (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hZ).prob H := by
  classical
  let p := rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
    huU hyB r1 r2 hn
  have h1 : p.expect (rt.acceptedWeight B hpos D hDI K h yI H) =
      p.expect (fun s : rt.ExtSample U Uset yI =>
        if s ∈ H then rt.acceptanceProduct B hpos D hDI K h
          (rt.phaseCoords D hDI s.1) s.1 else 0) := by
    unfold FinProb.expect acceptedWeight
    apply Finset.sum_congr rfl
    intro s _
    by_cases hH : s ∈ H <;> simp [hH]
  rw [h1, FinProb.expect_indicator]
  have hlaw : (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn hZ).prob H =
      (∑ s ∈ H, rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI
        huU hyB r1 r2 hn s) /
        rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
          huU hyB r1 r2 hn := by
    rw [FinProb.prob]
    unfold acceptedLaw
    rw [Finset.sum_div]
  rw [hlaw, mul_div_cancel₀ _ (ne_of_gt hZ)]
  apply Finset.sum_congr rfl
  intro s _
  unfold acceptedDensity
  rfl

lemma acceptedMass_ge_of_acceptedLaw_ge
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI))
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    {L c : ℝ} (hc : 0 ≤ c)
    (hL : L ≤ rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    (hcLaw : c ≤ (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn hZ).prob H) :
    L * c ≤
      (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H) := by
  rw [rt.acceptedMass_eq_totalAcceptedMass_mul_acceptedLaw_prob B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn H hZ]
  exact mul_le_mul hL hcLaw hc (le_of_lt hZ)

lemma acceptedMass_le_of_acceptedLaw_le
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (H : Finset (rt.ExtSample U Uset yI))
    (hZ : 0 < rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn)
    {c : ℝ}
    (hcLaw : (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI
      huU hyB r1 r2 hn hZ).prob H ≤ c) :
    (rt.extendedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).expect
        (rt.acceptedWeight B hpos D hDI K h yI H) ≤ c := by
  rw [rt.acceptedMass_eq_totalAcceptedMass_mul_acceptedLaw_prob B hpos hE D hDI K h δ τ c0
    hphase hU uI yI huU hyB r1 r2 hn H hZ]
  calc
    rt.totalAcceptedMass B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn *
        (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn hZ).prob H
        ≤ 1 * (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn hZ).prob H :=
          mul_le_mul_of_nonneg_right
            (rt.totalAcceptedMass_le_one B hpos hE D hDI K h δ τ c0 hphase hU uI yI
              huU hyB r1 r2 hn)
            (FinProb.prob_nonneg _ _)
    _ = (rt.acceptedLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
            r1 r2 hn hZ).prob H := by ring
    _ ≤ c := hcLaw

end LeafRootedTree

end LeafCondition
