import LeafCondition.PhaseCoinLaw

/-! # The coin-augmented probability of an accepted support event

For a set `S` of extended samples, the coin-augmented probability of
`{ (s, c) : s ∈ S, all coins true }` is the accepted mass of `S`
(the sum of `acceptedDensity` over `S`).
-/

namespace LeafCondition

open Finset
open scoped BigOperators

universe u

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

namespace LeafRootedTree

variable (rt : LeafRootedTree V)

set_option maxHeartbeats 1000000 in
lemma coinLaw_acceptedEvent_prob
    (B : BipartiteHost U) (hpos : ∀ v : U, 0 < deg B.G v) (hE : 0 < ecard B.G)
    (D : Finset V) (hDI : D ⊆ rt.I)
    (K : (J : Finset V) → RootKernel (U := U) rt J)
    (h : rt.PhaseWeights U) (δ τ c0 : ℝ)
    (hphase : rt.IsPhase B hpos hE D hDI K h δ τ c0)
    {Uset : Finset V} (hU : Uset ∈ rt.components D)
    (uI yI : ↥rt.I) (huU : uI.1 ∈ Uset) (hyB : yI.1 ∈ rt.Bset Uset)
    (r1 r2 : ↥(rt.Rset D)) (hn : 0 < B.n)
    (S : Finset (rt.ExtSample U Uset yI)) :
    (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2 hn).prob
        (Finset.univ.filter
          (fun sc : rt.ExtSample U Uset yI × (↥(rt.components D) → Bool) =>
            sc.1 ∈ S ∧ sc.2 = (fun _ : ↥(rt.components D) => true))) =
      ∑ s ∈ S,
        rt.acceptedDensity B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
          r1 r2 hn s := by
  classical
  have hprob : (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
        r1 r2 hn).prob
        (Finset.univ.filter
          (fun sc : rt.ExtSample U Uset yI × (↥(rt.components D) → Bool) =>
            sc.1 ∈ S ∧ sc.2 = (fun _ : ↥(rt.components D) => true))) =
      ∑ s : rt.ExtSample U Uset yI,
        if s ∈ S then
          (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
            hn).mass (s, fun _ : ↥(rt.components D) => true)
        else 0 := by
    rw [FinProb.prob, Finset.sum_filter]
    rw [← Finset.univ_product_univ]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single (fun _ : ↥(rt.components D) => true)]
    · simp
    · intro c _ hc
      simp [hc]
    · intro h
      simp at h
  have hS : (∑ s : rt.ExtSample U Uset yI,
        if s ∈ S then
          (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
            hn).mass (s, fun _ : ↥(rt.components D) => true)
        else 0) =
      ∑ s ∈ S,
        (rt.coinLaw B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB r1 r2
          hn).mass (s, fun _ : ↥(rt.components D) => true) := by
    rw [← Finset.sum_filter]
    simp
  rw [hprob, hS]
  apply Finset.sum_congr rfl
  intro s _
  rw [rt.coinLaw_mass_pair B hpos hE D hDI K h δ τ c0 hphase hU uI yI huU hyB
    r1 r2 hn s (fun _ : ↥(rt.components D) => true)]
  have hpi : (FinProb.pi (fun J : ↥(rt.components D) =>
      bernoulli (rt.componentCoinProb h D hDI s J)
        (rt.localTest_nonneg B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
          ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J))
        (rt.localTest_le_one B h hphase.2.2.2.1 (rt.phaseCoords D hDI s.1) J
          ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)))).mass
      (fun _ : ↥(rt.components D) => true) =
      ∏ J : ↥(rt.components D), rt.componentCoinProb h D hDI s J := by
    rw [FinProb.pi_apply]
    apply Finset.prod_congr rfl
    intro J _
    simp [bernoulli]
  rw [hpi]
  have hprod : (∏ J : ↥(rt.components D), rt.componentCoinProb h D hDI s J) =
      rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1 := by
    change (∏ J : ↥(rt.components D),
        rt.localTest h D hDI (rt.phaseCoords D hDI s.1) J
          ((rt.innerFunEquiv (U := U) D hDI s.1.1).2 J)) =
      rt.acceptanceProduct B hpos D hDI K h (rt.phaseCoords D hDI s.1) s.1
    rfl
  rw [hprod]
  rfl

end LeafRootedTree

end LeafCondition
